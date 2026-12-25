#ifdef TARGET_DEFS_ONLY

// Number of registers available to allocator:
#ifdef TCC_RISCV_ilp32
// TODO add temporary and saved registers here once I figure out how TCC works
// NOTE: s0 is used as fp and s1 is used as tmp reg in load_symofs
#define NB_REGS 17 // t0-t6, a0-a7, ra, sp, (fa0-fa7) aliases for a0-a7
#else
#define NB_REGS 26 // t0-t6, a0-a7, fa0-fa7, xxx, ra, sp
#endif
#define NB_ASM_REGS 32
#define CONFIG_TCC_ASM

// define tcc register number for argument registers
#define TREG_R( x ) ( x + 7 )  // a0-a7 (for tcc these start at 7)
#define TREG_F( x ) ( x + NB_REGS ) // fa0-fa7 (we are aliasing these to a0-a7)

// Register classes sorted from more general to more precise:
#define RC_INT ( 1 << 0 )
#ifdef TCC_RISCV_ilp32
#define RC_FLOAT RC_INT
#else
#define RC_FLOAT ( 1 << 1 )
#endif

// define classes for function argument registers
#define RC_R( x ) ( 1 << ( 2 + ( x ) ) )  // x = 0..7
#define RC_F( x ) ( 1 << ( 2 + 15 + ( x ) ) ) // x = 0..7
#define RC_R_MASK 0x03FC

#define RC_IRET RC_R( 0 ) // int return register class
#define RC_IRE2 RC_R( 1 ) // int 2nd return register class
#define RC_FRET RC_F( 0 ) // float return register class
#define RC_FRE2 RC_F( 1 ) // float 2nd return register class

#define REG_IRET ( TREG_R( 0 ) ) // int return register number
#define REG_IRE2 ( TREG_R( 1 ) ) // int 2nd return register number
#ifdef TCC_RISCV_ilp32
// floating-point arguments are returned in int register
#define REG_FRET ( TREG_R( 0 ) )
#define REG_FRE2 ( TREG_R( 1 ) )
#else
#define REG_FRET ( TREG_F( 0 ) ) // float return register number
#define REG_FRE2 ( TREG_F( 1 ) ) // float 2nd return register number
#endif

#define PTR_SIZE 4

#define LDOUBLE_SIZE 16
#define LDOUBLE_ALIGN 16

#define MAX_ALIGN 16

#define CHAR_IS_UNSIGNED

#else
#define USING_GLOBALS
#include "riscv_utils.h"
#include "tcc.h"
#include <assert.h>

#ifdef TCC_RISCV_ilp32
ST_DATA const char *const target_machine_defs = "__riscv\0"
                                                "__riscv_xlen 32\0"
                                                "__riscv_div\0"
                                                "__riscv_mul\0"
                                                "__riscv_float_abi_soft\0";
#else
ST_DATA const char *const target_machine_defs = "__riscv\0"
                                                "__riscv_xlen 32\0"
                                                "__riscv_flen 32\0"
                                                "__riscv_div\0"
                                                "__riscv_mul\0"
                                                "__riscv_fdiv\0"
                                                "__riscv_fsqrt\0"
                                                "__riscv_float_abi_double\0";
#endif

#define XLEN 4

#define TREG_RA (NB_REGS - 2)
#define TREG_SP (NB_REGS - 1)

ST_DATA const int reg_classes[ NB_REGS ] = {
    // general registers (t0-t6)
    RC_INT, RC_INT, RC_INT, RC_INT, RC_INT, RC_INT, RC_INT, 
#ifdef TCC_RISCV_ilp32
    // Integer/Float Function Arguments
    RC_INT | RC_R( 0 ) | RC_F( 0 ),
    RC_INT | RC_R( 1 ) | RC_F( 1 ),
    RC_INT | RC_R( 2 ) | RC_F( 2 ),
    RC_INT | RC_R( 3 ) | RC_F( 3 ),
    RC_INT | RC_R( 4 ) | RC_F( 4 ),
    RC_INT | RC_R( 5 ) | RC_F( 5 ),
    RC_INT | RC_R( 6 ) | RC_F( 6 ),
    RC_INT | RC_R( 7 ) | RC_F( 7 ),
#else
    // Integer Function Arguments
    RC_INT | RC_R( 0 ), RC_INT | RC_R( 1 ),
    RC_INT | RC_R( 2 ), RC_INT | RC_R( 3 ),
    RC_INT | RC_R( 4 ), RC_INT | RC_R( 5 ),
    RC_INT | RC_R( 6 ), RC_INT | RC_R( 7 ),
    // Floating point function arguments
    RC_FLOAT | RC_F( 0 ), RC_FLOAT | RC_F( 1 ),
    RC_FLOAT | RC_F( 2 ), RC_FLOAT | RC_F( 3 ),
    RC_FLOAT | RC_F( 4 ), RC_FLOAT | RC_F( 5 ),
    RC_FLOAT | RC_F( 6 ), RC_FLOAT | RC_F( 7 ),
#endif
    1 << TREG_RA, 1 << TREG_SP };

#if defined( CONFIG_TCC_BCHECK )
static addr_t func_bound_offset;
static unsigned long func_bound_ind;
ST_DATA int func_bound_add_epilog;
#endif

// convert tcc reg into physical integer reg
static int ireg( int r )
{
    if( r == TREG_RA )
        return 1; // ra
    if( r == TREG_SP )
        return 2; // sp

    if( r < 0 || r >= 15 ) {
        tcc_error( "[ireg] internal error: unexpected register value %d\n", r );
    }
    // 0~1: t0-t2 (x5-x7)
    if ( r <= 2 )
        return r + 5;
    // 2~6: t3-t6 (x28-x31)
    if (r > 2 && r <= 6)
        return ( r - 3 ) + 28;
    // 7~14: a0-a7 (x10-x17)
    return ( r - 7 ) + 10;
}

static int is_ireg( int r )
{
    return (unsigned)r < 15 || r == TREG_RA || r == TREG_SP;
}

static int freg( int r )
{
#ifdef TCC_RISCV_ilp32
    tcc_error("freg shouldn't be called in ilp32!");
#else
    assert( r >= 15 && r < 23 );
    return r - 8 + 10; // tccfX --> faX == f(10+X)
#endif
}

static int is_freg( int r )
{
#ifdef TCC_RISCV_ilp32
    return r >= NB_REGS && r < NB_REGS + 8;
#else
    return r >= 15 && r < 23;
#endif
}

// ---------------------- opcode helper functions ------------------------------------------------//

ST_FUNC void o( unsigned int opcode )
{
    int ind1 = ind + 4;
    if( nocode_wanted ) {
        return;
    }
    if( ind1 > cur_text_section->data_allocated ) {
        section_realloc( cur_text_section, ind1 );
    }
    write32le( cur_text_section->data + ind, opcode );
    ind = ind1;
}

static void ER(
    uint32_t opcode, uint32_t func3, uint32_t rd, uint32_t rs1, uint32_t rs2, uint32_t func7 )
{
    o( opcode | func3 << 12 | rd << 7 | rs1 << 15 | rs2 << 20 | func7 << 25 );
    tcc_warning("[tcc-riscv32]: direct ER call, switch to emit_XXX code");
}


/*
 * Loads symbol offsets from the symbol on the value stack and puts its base into an register
 * r is the preferred tcc register to put base address, will allocate one if -1
 * r is changed to physical register
 * return the offset from base register
 */
static int load_symofs( int *r, SValue *sv, int forstore )
{
    int doload = 0;
    int rd;                               // return register (physical register)
    int sv_constant = sv->c.i;            // stack value constant (narrowed from u64)
    int stack_value = sv->r & VT_VALMASK; // stack value
    int offset = sv_constant;             // calculated offset

    // get the riscv register
    rd = ireg( is_ireg( *r ) ? *r : get_reg( RC_INT ) );

    // check if we are dealing with a named symbol. If we are, we need to generate a
    // relocation entry that loads the value into our local register.
    if( sv->r & VT_SYM ) {
        addr_t addend = 0; // offset value when generating a relocation entry
        int type;
        Sym label = { 0 };
        doload = 1;
        label.type.t = VT_VOID | VT_STATIC;

        assert( stack_value == VT_CONST );

        if( LARGE_IMM( sv_constant ) ) {
            tcc_error( "unimp: large addend for global address (0x%lx)", (long)sv_constant );
        }

        if( sv->sym->type.t & VT_STATIC ) { // XXX do this per linker relax
            addend = sv_constant;
            offset = 0;
            // offset is probably loaded already, we don't need to generate a load in this case
            doload = 0;
        }
        // generate a relocation entry with the generated offset
        greloca( cur_text_section, sv->sym, ind, R_RISCV_PCREL_HI20, addend );

        if( !nocode_wanted ) {
            put_extern_sym( &label, cur_text_section, ind, 0 );
        }
        // immediate value is 0 so that the linker can load values into it
        emit_AUIPC( rd, 0 );

        type = ( doload || !forstore ) ? R_RISCV_PCREL_LO12_I : R_RISCV_PCREL_LO12_S;
        greloca( cur_text_section, &label, ind, type, 0 );
        if( doload ) {
            emit_ADDI( rd, rd, 0 ); // lw RR, 0(RR)
        }
    }
    // if the stack value is a pointer
    else if( stack_value == VT_LOCAL || stack_value == VT_LLOCAL ) {
        int s0 = 8;
        rd = s0;
        if( sv_constant != sv->c.i ) {
            tcc_error( "unimp: store(giant local off) (0x%lx)", sv->c.i );
        }
        if( LARGE_IMM( sv_constant ) ) {
            int s1 = 9;
            emit_LUI( s1, IMM_HIGH(sv_constant) );
            emit_ADD( s1, s0 , s1);
            offset = SIGNED_IMM_LOW(sv_constant);
            rd = s1;
        }
    }
    else {
        tcc_error( "uhh" );
    }
    *r = rd;
    return offset;
}

static void load_large_constant( int rr, int fc, uint32_t pi )
{
    // tcc_error( "don't call this on rv32'" );
    if( fc < 0 )
        pi++;
    emit_LUI( rr, IMM_HIGH( pi ) );
    emit_ADDI( rr, rr, IMM_LOW( pi ) );
    emit_SLLI( rr, rr, 12 );
    emit_ADDI( rr, rr, IMM_LOW( fc ) );
    emit_SLLI( rr, rr, 12 );
    emit_ADDI( rr, rr, IMM_LOW( fc ) );
    emit_SLLI( rr, rr, 8 );
}

/*
 * Similar to load this takes a stack value (sv) and stores it into a register (r)
 * However, we know that the thing on the stack is an lvalue (it has a name) and therefore
 * in order to move it to a register we need to get the address of the named thing
 */
static void load_lvalue( int r, SValue *sv )
{
    // get the actual physical register we want to store stuff into
    int dest_reg = is_ireg( r ) ? ireg( r ) : freg( r ); // rr
    int lvar_offset = sv->c.i;                           // fc
    int stack_type = sv->type.t & VT_BTYPE;              // bt
    int is_unsigned = (sv->type.t & VT_UNSIGNED) != 0;
    int stack_reg = sv->r;                               // fr
    int masked_stack_reg = stack_reg & VT_VALMASK;       // v // stack_reg_type
    int align;
    int rs1;

    int size = type_size( &sv->type, &align );

    //assert( !is_freg( r ) || stack_type == VT_FLOAT || stack_type == VT_DOUBLE );
    if( stack_type == VT_FUNC ) { /* XXX should be done in generic code */
        size = PTR_SIZE;
    }
    // what do we do with 128-bit values
    //else if( stack_type == VT_LDOUBLE) {
    //    int r2 = sv->r2;
    //    dest_reg2 = is_ireg( r2 ) ? ireg( r2 ) : freg( r2 );
    //}

    if (stack_type == VT_DOUBLE) {
        size = align = 4;
    }

    //if (is_float(stack_type)){
    //    printf("[load_lvalue]: floating point type %d, size %d\n", stack_type, size);
    //}

    // offset is on the stack
    if( masked_stack_reg == VT_LOCAL || ( stack_reg & VT_SYM ) ) {
        rs1 = r;
        lvar_offset = load_symofs( &rs1, sv, 0 );
    }
    // case where our lvalue location is stored in a register
    else if( masked_stack_reg < VT_CONST ) {
        rs1 = ireg( masked_stack_reg );
        lvar_offset = 0; // XXX store ofs in LVAL(reg)
    }
    // lvalue, offset on the stack
    else if( masked_stack_reg == VT_LLOCAL ) {
        rs1 = r;
        lvar_offset = load_symofs( &rs1, sv, 0 );
        emit_LW( dest_reg, rs1, lvar_offset );
        rs1 = dest_reg;
        lvar_offset = 0;
    }
    else if( masked_stack_reg == VT_CONST ) {
        int64_t si = sv->c.i;
        si >>= 32;
        if( si != 0 ) {
            printf( "[load_lvalue] 64-bit constant\n" );
            load_large_constant( dest_reg, lvar_offset, si );
            lvar_offset &= 0xff;
        }
        else {
            // handle constant loads here
            emit_LUI( dest_reg, IMM_HIGH( lvar_offset ) );
            lvar_offset = IMM_LOW( lvar_offset );
        }
        rs1 = dest_reg;
    }
    else {
        tcc_error( "unimp: load(non-local lval)" );
    }

    if (size > 2*XLEN){
        tcc_error("[internal error] load sizes > %d bytes should be on the stack", 2*XLEN);
    }
    // TODO handle floating pont, 64-bit values, and 128-bit values
    if (is_unsigned) {
        switch( size ) {
            case 1: emit_LBU( dest_reg, rs1, lvar_offset ); break;
            case 2: emit_LHU( dest_reg, rs1, lvar_offset ); break;
            case 4: emit_LW( dest_reg, rs1, lvar_offset ); break;
            default: tcc_error( "unexpected load size: %d", size );
        }
    }else {
        switch( size ) {
            case 1: emit_LB( dest_reg, rs1, lvar_offset ); break;
            case 2: emit_LH( dest_reg, rs1, lvar_offset ); break;
            case 4: emit_LW( dest_reg, rs1, lvar_offset ); break;
            default: tcc_error( "unexpected load size: %d", size );
        }
    }
}

/*
 * load a stack value into a register meaning we need to put the thing stored in sv into r
 * r is the register we want to load stuff into, and sv is the tcc stack value
 *
 * this function also handles generating comparison and branch instructions
 * we need to check what the type of stack value we have is since we might need to do drastically
 * different things depending on whether sv is an lvalue (i.e. a pointer to the thing we want)
 */
ST_FUNC void load( int r, SValue *sv )
{
    int dest_reg = is_ireg( r ) ? ireg( r ) : freg( r ); // rr
    int lvar_offset = sv->c.i;                           // fc
    int stack_type = sv->type.t & VT_BTYPE;              // bt
    int stack_reg = sv->r;                               // fr
    int masked_stack_reg = stack_reg & VT_VALMASK;       // v

    // loading to an lvalue i.e. pointer into register
    if( stack_reg & VT_LVAL ) {
        load_lvalue( r, sv );
    }
    else if( masked_stack_reg == VT_CONST ) {
        int rs1 = 0; // For addi, default to x0

        //assert( !is_float( sv->type.t ) && is_ireg( r ) );
        // We need to add Svalue.sym to the constant
        if( stack_reg & VT_SYM ) {
            rs1 = r;
            lvar_offset = load_symofs( &rs1, sv, 0 );
        }


        if( LARGE_IMM( lvar_offset ) ) {
            rs1 = dest_reg;
            emit_LUI( dest_reg, IMM_HIGH( lvar_offset ) );
        }
        if( lvar_offset || ( dest_reg != rs1 ) || ( stack_reg & VT_SYM ) ) {
            emit_ADDI( dest_reg, rs1, IMM_LOW( lvar_offset ) );
        }
        else {
            tcc_internal_error( "[riscv32-backend load] Unexpected situation" );
        }
    }
    else if( masked_stack_reg == VT_LOCAL ) {
        lvar_offset = load_symofs( &r, sv, 0 );
        emit_ADDI( dest_reg, r, lvar_offset );
    }
    else if( masked_stack_reg < VT_CONST ) { /* reg-reg */
        // assert(!lvar_offset); XXX support offseted regs
        if( is_freg( r ) && is_freg( masked_stack_reg ) ) {
            ER( 0x53, 0, dest_reg, freg( masked_stack_reg ), freg( masked_stack_reg ),
                stack_type == VT_DOUBLE ? 0x11 : 0x10 ); // fsgnj.[sd] Rd, V, V == fmv.[sd] Rd, V
            tcc_internal_error( "things be happening" );
        }
        else if( is_ireg( r ) && is_ireg( masked_stack_reg ) ) {
            emit_ADDI( dest_reg, ireg( masked_stack_reg ), 0 );
        }
        else {
            tcc_warning("riscv32 floating point support is experimental");
            emit_MV(dest_reg, is_freg(masked_stack_reg) ?
                freg(masked_stack_reg) : ireg(masked_stack_reg));
            emit_NOP();
            emit_NOP();
        }
    }
    // Value is stored in the CPU flag from a comparison operation. Put it in a safe place.
    else if( masked_stack_reg == VT_CMP ) {
        // printf( "[load] comparison op\n" );
        int op = vtop->cmp_op;
        int a = vtop->cmp_r & 0xff;
        int b = ( vtop->cmp_r >> 8 ) & 0xff;
        // TODO cleanup this code so that it uses more of the pseudo operation
        switch( op ) {
            case TOK_ULE:
            case TOK_ULT: emit_SLTU( dest_reg, a, b ); break;
            case TOK_UGE:
            case TOK_UGT: emit_SLTU( dest_reg, b, a ); break;
            case TOK_LT:
            case TOK_GE: emit_SLT( dest_reg, a, b ); break;
            case TOK_LE:
            case TOK_GT: emit_SLT( dest_reg, b, a ); break;

            case TOK_NE:
            case TOK_EQ:
                // we only need to subtract if the comparison isn't already against zero
                // we check if the comparison is against zero by checking if the two source
                // registers are different from the destination
                if( dest_reg != a || b ) {
                    emit_SUB( dest_reg, a, b ); // sub d, a, b
                }
                if( op == TOK_NE ) {
                    emit_SNEZ( dest_reg, dest_reg ); // sltu d, x0, d == snez d,d
                }
                else {
                    emit_SEQZ( dest_reg, dest_reg ); // sltiu d, d, 1 == seqz d,d
                }
                break;
            default: printf( "[load] unknown comparison\n" ); break;
        }
        switch( op ) {
            default: break;
            case TOK_ULE:
            case TOK_UGE:
            case TOK_LE:
            case TOK_GE:
                emit_XORI( dest_reg, dest_reg, 1 );
                // printf( "[load] comparison generated xori\n" );
                break;
        }
    }
    else if( ( masked_stack_reg & ~1 ) == VT_JMP ) {
        int t = masked_stack_reg & 1;
        assert( is_ireg( r ) );
        emit_ADDI( dest_reg, 0, t ); // addi Rd, x0, t
        gjmp_addr( ind + 8 );
        gsym( lvar_offset );
        emit_ADDI( dest_reg, 0, t ^ 1 ); // addi Rd, x0, !t
    }
    else {
        tcc_error( "unimp: load(non-const)" );
    }
}

/*
 * Store: push a value from a register (r) to a stack location(sv)
 * sv should be an lvalue(a pointer to somewhere in memory)
 */
ST_FUNC void store( int r, SValue *sv )
{
    int stack_reg = sv->r;
    int stack_reg_type = stack_reg & VT_VALMASK;
    int stack_type = sv->type.t & VT_BTYPE;

    int src_reg = is_ireg( r ) ? ireg( r ) : freg( r );
    int loc_reg = 8; // s0
    int offset = sv->c.i;

    // Get the size and alignment of the stack value we are writing to
    int align;
    int size = type_size( &sv->type, &align );

    // Make sure we can perform the operation (if floating point)
    //assert( !is_float( stack_type ) || is_freg( r ) || stack_type == VT_LDOUBLE );

    /* long doubles are in two integer registers, but the load/store
       primitives only deal with one, so do as if it's one reg.  */
    if( stack_type == VT_LDOUBLE ) {
        size = align = 8;
    }
    if( stack_type == VT_STRUCT ) {
        tcc_error( "unimp: store(struct)" );
    }
    if( size > 8 ) {
        tcc_error( "unimp: large sized store" );
    }
    // caller takes the responsibility for splitting anything that USING_TWO_WORDS
    if (stack_type == VT_DOUBLE || stack_type == VT_LLONG) {
        size = align = 4;
    }
    //if (is_float(stack_type)){
    //    printf("[store]: floating point type %d, size %d\n", stack_type, size);
    //}

    // sv should be a pointer
    assert( stack_reg & VT_LVAL );
    // load the correct address into the loc_reg register
    // Destination address is a named symbol or a runtime stack value
    if( stack_reg_type == VT_LOCAL || ( stack_reg & VT_SYM ) ) {
        loc_reg = -1;
        offset = load_symofs( &loc_reg, sv, 1);
    }
    // Destination address is stored in a register
    else if( stack_reg_type < VT_CONST ) {
        loc_reg = ireg( stack_reg_type );
        offset = 0; // XXX support offsets regs
    }
    // Destination address is a const
    else if( stack_reg_type == VT_CONST ) {
        uint64_t offset_hi = ( sv->c.i >> 32 );
        if( offset_hi != 0 ) {
            load_large_constant( loc_reg, offset, offset_hi );
            offset &= 0xff;
        }
        else {
            // lui RR, upper(fc)
            emit_LUI( loc_reg, IMM_HIGH( offset ) );
            offset = IMM_LOW( offset );
        }
    }
    else {
        tcc_error( "implement me: %s(!local)", __FUNCTION__ );
    }

    // TODO: store floating point and 128-bit values
    if (size > 2*XLEN){
        tcc_error("[internal error] store sizes > %d bytes should be on the stack", 2*XLEN);
    }
    // store the value from the source register into the location pointed by
    // loc_reg with offset
    switch( size ) {
        case 1: emit_SB( loc_reg, src_reg, offset ); break;
        case 2: emit_SH( loc_reg, src_reg, offset ); break;
        case 4: emit_SW( loc_reg, src_reg, offset ); break;
        default: tcc_error( "unexpected store size: %d", size );
    }
}

static void gcall_or_jmp( int docall )
{
    int tr = docall ? 1 : 5; // ra or t0
    if( ( vtop->r & ( VT_VALMASK | VT_LVAL ) ) == VT_CONST &&
        ( ( vtop->r & VT_SYM ) && vtop->c.i == (int)vtop->c.i ) ) {
        /* constant symbolic case -> simple relocation */
        greloca( cur_text_section, vtop->sym, ind, R_RISCV_CALL_PLT, (int)vtop->c.i );
        // auipc TR, 0 %call(func)
        // jalr  TR, r(TR)
        emit_AUIPC( tr, 0 );
        emit_JALR( tr, tr, 0 );
    }
    else if( vtop->r < VT_CONST ) {
        int r = ireg( vtop->r );
        emit_JALR( tr, r, 0 );
    }
    else {
        int r = TREG_RA;
        load( r, vtop );
        r = ireg( r );
        emit_JALR( tr, r, 0 );
    }
}

#if defined( CONFIG_TCC_BCHECK )

static void gen_bounds_call( int v )
{
    Sym *sym = external_helper_sym( v );

    greloca( cur_text_section, sym, ind, R_RISCV_CALL_PLT, 0 );
    o( 0x17 | ( 1 << 7 ) ); // auipc TR, 0 %call(func)
    emit_JALR(1,1,0);//EI( 0x67, 0, 1, 1, 0 ); // jalr  TR, r(TR)

}

static void gen_bounds_prolog( void )
{
    tcc_error( "no bounds checking" );
    /* leave some room for bound checking code */
    func_bound_offset = lbounds_section->data_offset;
    func_bound_ind = ind;
    func_bound_add_epilog = 0;
    o( 0x00000013 ); /* ld a0,#lbound section pointer */
    o( 0x00000013 );
    o( 0x00000013 ); /* nop -> call __bound_local_new */
    o( 0x00000013 );
}

static void gen_bounds_epilog( void )
{
    addr_t saved_ind;
    addr_t *bounds_ptr;
    Sym *sym_data;
    Sym label = { 0 };
    int offset_modified = func_bound_offset != lbounds_section->data_offset;

    tcc_error( "no bounds checking" );

    if( !offset_modified && !func_bound_add_epilog )
        return;

    /* add end of table info */
    bounds_ptr = section_ptr_add( lbounds_section, sizeof( addr_t ) );
    *bounds_ptr = 0;

    sym_data = get_sym_ref(
        &char_pointer_type, lbounds_section, func_bound_offset, lbounds_section->data_offset );

    label.type.t = VT_VOID | VT_STATIC;
    /* generate bound local allocation */
    if( offset_modified ) {
        saved_ind = ind;
        ind = func_bound_ind;
        put_extern_sym( &label, cur_text_section, ind, 0 );
        greloca( cur_text_section, sym_data, ind, R_RISCV_PCREL_HI20, 0 );
        o( 0x17 | ( 10 << 7 ) ); // auipc a0, 0 %pcrel_hi(sym)+addend
        greloca( cur_text_section, &label, ind, R_RISCV_PCREL_LO12_I, 0 );
        emit_LW(10, 10, 0); //EI( 0x03, 2, 10, 10, 0 ); // lw a0, 0(a0)
        gen_bounds_call( TOK___bound_local_new );
        ind = saved_ind;
        label.c = 0; /* force new local ELF symbol */
    }

    /* generate bound check local freeing */
    o( 0xe02a1101 ); /* addi sp,sp,-32  sd   a0,0(sp)   */
    o( 0xa82ae42e ); /* sd   a1,8(sp)   fsd  fa0,16(sp) */
    put_extern_sym( &label, cur_text_section, ind, 0 );
    greloca( cur_text_section, sym_data, ind, R_RISCV_PCREL_HI20, 0 );
    o( 0x17 | ( 10 << 7 ) ); // auipc a0, 0 %pcrel_hi(sym)+addend
    greloca( cur_text_section, &label, ind, R_RISCV_PCREL_LO12_I, 0 );
    emit_LW(10, 10, 0); //EI( 0x03, 2, 10, 10, 0 ); // lw a0, 0(a0)
    gen_bounds_call( TOK___bound_local_delete );
    o( 0x65a26502 ); /* ld   a0,0(sp)   ld   a1,8(sp)   */
    o( 0x61052542 ); /* fld  fa0,16(sp) addi sp,sp,32   */
}
#endif

static void reg_pass_rec( CType *type, int *rc, int *fieldofs, int ofs )
{
    /*
     * prc[0] the number of required registers,
     *        -1 means argument can't be stored in register
     * prc[1/2] the type of first/second register
     *
     * fieldofs[0] not used
     * fieldofs[1/2] [3:0] is type, other is offset
     */
    int c_type = type->t & VT_BTYPE;
    if( c_type == VT_STRUCT ) {
        Sym *f;
        if( type->ref->type.t == VT_UNION ) {
            rc[ 0 ] = -1;
        }
        else {
            for( f = type->ref->next; f; f = f->next )
                reg_pass_rec( &f->type, rc, fieldofs, ofs + f->c );
        }
    }
    else if( type->t & VT_ARRAY ) {
        if( type->ref->c < 0 || type->ref->c > 2 ) {
            rc[ 0 ] = -1;
        }
        else {
            int a, sz = type_size( &type->ref->type, &a );
            reg_pass_rec( &type->ref->type, rc, fieldofs, ofs );
            if( rc[ 0 ] > 2 || ( rc[ 0 ] == 2 && type->ref->c > 1 ) ) {
                rc[ 0 ] = -1;
            }
            else if( type->ref->c == 2 && rc[ 0 ] && rc[ 1 ] == RC_FLOAT ) {
                rc[ ++rc[ 0 ] ] = RC_FLOAT;
                fieldofs[ rc[ 0 ] ] = ( ( ofs + sz ) << 4 ) 
                                    | ( type->ref->type.t & VT_BTYPE );
            }
            else if( type->ref->c == 2 ) {
                rc[ 0 ] = -1;
            }
        }
    }
    // 2x registers filled, already punting, or 2x register int type
    else if( rc[ 0 ] == 2 || rc[ 0 ] < 0 || c_type == VT_LLONG ) {
        rc[ 0 ] = -1;
    }
    // handle single parameter and floating point 
    else if( !rc[ 0 ] || rc[ 1 ] == RC_FLOAT || is_float( c_type ) ) {
        if ( c_type == VT_LDOUBLE ) {
            rc [ 0 ] = -1;
        }
        // doubles get stored in 2x registers
        else if (c_type == VT_DOUBLE) {
            rc[ 0 ] = 2;
            rc[ 1 ] = rc[ 2 ] = RC_FLOAT;
            // set the offset and type of 1st and 2nd register
            // [3:0] is type [31:4] is offset
            fieldofs[ 1 ] = (  ofs         << 4 ) | VT_DOUBLE;
            fieldofs[ 2 ] = ( (ofs + XLEN) << 4 ) | VT_DOUBLE;
        }
        // single register parameter
        else {
            rc[ ++rc[ 0 ] ] = is_float( c_type ) ? RC_FLOAT : RC_INT;

            fieldofs[ rc[ 0 ] ] = ( ofs << 4 )
                                | ( c_type == VT_PTR ? VT_INT : c_type );
        }
    }
    // default is to punt
    else {
        rc[ 0 ] = -1;
    }
}

static void reg_pass( CType *type, int *prc, int *fieldofs, int named )
{
    /*
     * prc[0] the number of required registers,
     *        -1 means argument can't be stored in register
     * prc[1/2] the type of first/second register
     *
     * fieldofs[0] not used
     * fieldofs[1/2] [3:0] is type, other is offset
     */

    // clear prc and fieldoffs
    for( int i = 0; i < 3; ++i ) {
        prc[ i ]      = 0;
        fieldofs[ i ] = 0;
    }
    reg_pass_rec( type, prc, fieldofs, 0 );
    if( prc[ 0 ] <= 0 || !named ) {
        int align, size = type_size( type, &align );
        prc[ 0 ] = ( size + 3 ) >> 2;
        assert( size <= 2*XLEN ); // We can't handle more than 8 bytes
        prc[ 1 ] = prc[ 2 ] = RC_INT;
        fieldofs[ 1 ] = ( 0 << 4 )
                      | (  size <= 1 ? VT_BYTE
                         : size <= 2 ? VT_SHORT
                                     : VT_INT );
        fieldofs[ 2 ] = ( 4 << 4 )
                      | (  size <= 5 ? VT_BYTE
                         : size <= 6 ? VT_SHORT
                                     : VT_INT );
    }
}

ST_FUNC void gfunc_call( int nb_args )
{
    int i, align, size, areg[ 2 ];
    /* info[x]: // might contain errors
    *      28       20        16        12     7   6   5 4     0
    * ┌───┬───────────┬─────────┬─────────┬─────┬─────┬─┬─┬─────┐
    * │   │ offset of │ type of │ type of │ 2nd │ by  │*│$│ 1st │
    * │   │ 2nd reg   │ 2nd reg │ 1st reg │ reg^│ ref │ │ │ reg │
    * └───┴───────────┴─────────┴─────────┴─────┴─────┴─┴─┴─────┘
    *  ^:when `by ref` == 1. this is tempofs. Or,
    *    when 0, means 2nd reg is not used. so 1 is a0, 2 is a1 a.s.o.
    *  *: when 1, means this arg is transferred by stack because no reg is available
    *  $: when 1, only half of the arg can be transferred by reg
    */
    int *info = tcc_malloc( ( nb_args + 1 ) * sizeof( int ) );
    int stack_adj = 0, tempspace = 0, stack_add, ofs, splitofs = 0;
    SValue *sv; // Point to the argument on the vstack
    Sym *sa;    // Link list of function arguments defined by prototype
    const uint32_t t0 = 5;
    const uint32_t sp = 2;

#ifdef CONFIG_TCC_BCHECK
    int bc_save = tcc_state->do_bounds_check;
    if( tcc_state->do_bounds_check )
        gbound_args( nb_args );
#endif
    // The base integer calling convention provides eight argument registers, a0-a7
    areg[ 0 ] = 0; /* int arg regs */
    areg[ 1 ] = 0; /* float arg regs */
    sa = vtop[ -nb_args ].type.ref->next;
    for( i = 0; i < nb_args; i++ ) {
        int nregs, byref = 0, tempofs;
        int prc[ 3 ], fieldofs[ 3 ];
        sv = &vtop[ 1 + i - nb_args ];
        sv->type.t &= ~VT_ARRAY; // XXX this should be done in tccgen.c
        size = type_size( &sv->type, &align );
        // Aggregates larger than 2×XLEN bits are passed by reference
        if( size > 2 * XLEN) {
            align = ( align < XLEN ) ? align : XLEN;
            tempspace = ( tempspace + align - 1 ) & -align;
            tempofs = tempspace;
            tempspace += size;
            size = align = PTR_SIZE;
            byref = 64 | ( tempofs << 7 );
        }
        reg_pass( &sv->type, prc, fieldofs, sa != NULL );
        // Variadic arguments with 2×XLEN-bit alignment and size at most 2×XLEN bits are passed in an aligned register pair
        if( !sa && align == 2 * XLEN && size <= 2 * XLEN ) {
            areg[ 0 ] = ( areg[ 0 ] + 1 ) & ~1;
        }
        nregs = prc[ 0 ]; // Regs required to transfer this arg
        if( size == 0 ) {
            info[ i ] = 0;
        }
        else if( ( prc[ 1 ] == RC_INT && areg[ 0 ] >= 8 ) ||
                 ( prc[ 1 ] == RC_FLOAT && areg[ 1 ] >= 16 ) ||
                 ( nregs == 2 && prc[ 1 ] == RC_FLOAT && prc[ 2 ] == RC_FLOAT &&
                     areg[ 1 ] >= 15 ) ||
                 ( nregs == 2 && prc[ 1 ] != prc[ 2 ] && ( areg[ 1 ] >= 16 || areg[ 0 ] >= 8 ) ) ) {
            info[ i ] = 32;
            if( align < XLEN )
                align = XLEN;
            stack_adj += ( size + align - 1 ) & -align;
            if( !sa ) /* one vararg on stack forces the rest on stack */
                areg[ 0 ] = 8, areg[ 1 ] = 16;
        }
        else {
            info[ i ] = areg[ prc[ 1 ] - 1 ]++;
            if( !byref )
                info[ i ] |= ( fieldofs[ 1 ] & VT_BTYPE ) << 12;
            //assert( !( fieldofs[ 1 ] >> 4 ) );
            if( nregs == 2 ) {
                if( prc[ 2 ] == RC_FLOAT || areg[ 0 ] < 8 )
                    info[ i ] |= ( 1 + areg[ prc[ 2 ] - 1 ]++ ) << 7;
                else {
                    /* Only half of the last arg can be transferred by reg */
                    info[ i ] |= 16;
                    stack_adj += XLEN;
                }
                if( !byref ) {
                    assert( ( fieldofs[ 2 ] >> 4 ) < 2048 );
                    info[ i ] |= fieldofs[ 2 ] << ( 12 + 4 ); // includes offset
                }
            }
        }
        info[ i ] |= byref;
        if( sa )
            sa = sa->next;
    }
    stack_adj = ( stack_adj + 15 ) & -16;
    tempspace = ( tempspace + 15 ) & -16;
    stack_add = stack_adj + tempspace;

    /* fetch cpu flag before generating any code */
    if( ( vtop->r & VT_VALMASK ) == VT_CMP )
        gv( RC_INT );

    if( stack_add ) {
        if( stack_add >= 0x1000 ) {
            emit_LUI( t0, IMM_HIGH( -stack_add ) );
            emit_ADDI( t0, t0, IMM_LOW( -stack_add ) );
            emit_ADD( sp, sp, t0 );
        }
        else {
            emit_ADDI( sp, sp, IMM_LOW( -stack_add ) );
        }
        for( i = ofs = 0; i < nb_args; i++ ) {
            if( info[ i ] & ( 64 | 32 ) ) {
                vrotb( nb_args - i );
                size = type_size( &vtop->type, &align );
                if( info[ i ] & 64 ) {
                    vset( &char_pointer_type, TREG_SP, 0 ); // argI SP_adr <- stack top
                    vpushi( stack_adj + ( info[ i ] >> 7 ) ); // argI SP_adr stack_offset
                    gen_op( '+' );  // argI offset_ptr
                    vpushv( vtop ); // argI offset_ptr offset_ptr
                    vrott( 3 );   // offset_ptr argI offset_ptr
                    indir();        // offset_ptr argI *offset_ptr
                    vtop->type = vtop[ -1 ].type;
                    vswap();        // offset_ptr *offset_ptr argI
                    vstore();       // offset_ptr *offset_ptr
                    vpop();         // offset_ptr
                    // size = align = 8;
                    size = align = 2 * PTR_SIZE;
                }
                if( info[ i ] & 32 ) {
                    if( align < XLEN )
                        align = XLEN;
                    /* Once we support offseted regs we can do this:
                       vset(&vtop->type, TREG_SP | VT_LVAL, ofs);
                       to construct the lvalue for the outgoing stack slot,
                       until then we have to jump through hoops.  */
                    vset( &char_pointer_type, TREG_SP, 0 );
                    ofs = ( ofs + align - 1 ) & -align;
                    vpushi( ofs );
                    gen_op( '+' );
                    indir();
                    vtop->type = vtop[ -1 ].type;
                    vswap();
                    vstore();
                    vtop->r = vtop->r2 = VT_CONST; // this arg is done
                    ofs += size;
                }
                vrott( nb_args - i );
            }
            else if( info[ i ] & 16 ) {
                assert( !splitofs );
                splitofs = ofs;
                ofs += PTR_SIZE;
            }
        }
    }
    for( i = 0; i < nb_args; i++ ) {
        // start working on the argument from back to front
        int ii = info[ nb_args - 1 - i ];
        int r = ii;
        int r2 = r;
        if( !( r & 32 ) ) {
            CType origtype;
            int loadt;
            r &= 15;
            r2 = r2 & 64 ? 0 : ( r2 >> 7 ) & 31; // check if r2 is used
            assert( r2 <= 16 );
            vrotb( i + 1 ); // now vtop is the i-th arg
            origtype = vtop->type;
            size = type_size( &vtop->type, &align );
            //printf("[gfunc_call]: arg %d, type %d\n", nb_args - 1 - i, origtype.t & VT_BTYPE);
            if( size == 0 )
                goto done;
            loadt = vtop->type.t & VT_BTYPE;
            if( loadt == VT_STRUCT ) {
                loadt = ( ii >> 12 ) & VT_BTYPE;
            }
            if( info[ nb_args - 1 - i ] & 16 ) {
                /* only half of the arg is in the reg */
                assert( !r2 );
                /* use a reg x1 to push the other half of this arg to stack */
                /* FIXME: It seems that this r2 will be ignored. Maybe delete this? */
                r2 = 1 + TREG_RA; // r2 will be decreased by 1 later. so add 1 here
            }
            if( loadt == VT_LLONG || loadt == VT_DOUBLE ) {
                assert( r2 );
                r2--; // for now on, r2 starts from 0
            }
            else if( r2 ) {
                printf("[gfunc_call]: lvalue -> %04x\n", vtop->r);
                test_lvalue();
                vpushv( vtop );
            }
            vtop->type.t = loadt | ( vtop->type.t & VT_UNSIGNED );
            gv( is_ireg(r) ? RC_R( r ) : RC_F( r ) );
            vtop->type = origtype;

            if( r2 && loadt != VT_LLONG && loadt != VT_DOUBLE ) {
                r2--;
                assert( r2 < 16 || r2 == TREG_RA );
                vswap();
                gaddrof();
                vtop->type = char_pointer_type;
                vpushi( ii >> 20 );
#ifdef CONFIG_TCC_BCHECK
                if( ( origtype.t & VT_BTYPE ) == VT_STRUCT ) {
                    tcc_state->do_bounds_check = 0;
                }
#endif
                gen_op( '+' );
#ifdef CONFIG_TCC_BCHECK
                tcc_state->do_bounds_check = bc_save;
#endif
                indir();
                vtop->type = origtype;
                loadt = vtop->type.t & VT_BTYPE;
                if( loadt == VT_STRUCT ) {
                    loadt = ( ii >> 16 ) & VT_BTYPE;
                }

                save_reg_upstack( r2, 1 );
                vtop->type.t = loadt | ( vtop->type.t & VT_UNSIGNED );
                load( r2, vtop ); //TODO: check this
                assert( r2 < VT_CONST );
                vtop--;
                vtop->r2 = r2;
            }
            if(info[ nb_args - 1 - i ] & 16) {
                emit_SW(2, ireg( vtop->r2 ),  splitofs ); // sw r2, splitofs(sp)
                vtop->r2 = VT_CONST;
            }
        done:
            vrott( i + 1 );
        }
    }
    vrotb( nb_args + 1 ); // now vtop is the function being called
    save_regs( nb_args + 1 );
    gcall_or_jmp( 1 );
    vtop -= nb_args + 1; // pop function and all args
    if( stack_add ) {
        const uint32_t t0 = 5;
        const uint32_t sp = 2;
        if( stack_add >= 0x1000 ) {
            emit_LUI( t0, IMM_HIGH( stack_add ) );
            emit_ADDI( t0, t0, IMM_LOW( stack_add ) );
            emit_ADD( sp, sp, t0 );
        }
        else {
            emit_ADDI( sp, sp, stack_add );
        }
    }
    tcc_free( info );
}

static int func_sub_sp_offset, num_va_regs, func_va_list_ofs;

ST_FUNC void gfunc_prolog( Sym *func_sym )
{
    CType *func_type = &func_sym->type;
    int i, addr, align, size;
    int param_addr = 0;
    int areg[ 2 ];
    Sym *sym;
    CType *type;

    sym = func_type->ref;
    loc = -XLEN * 2; // for ra and s0
    func_sub_sp_offset = ind;
    ind += 5 * 4; // skip stack expand now, to be filled in gfunc_epilog

    areg[ 0 ] = 0;
    areg[ 1 ] = 0;
    addr = 0;
    /* if the function returns by reference, then add an
       implicit pointer parameter */
    size = type_size( &func_vt, &align );
    if( size > 2 * XLEN ) {
        int s0 = 8;
        int loc_reg = s0; // s0
        int src_reg = ireg( areg[ 0 ]++ );

        loc -= 8;
        func_vc = loc;

        emit_SW( loc_reg, src_reg, loc );
        tcc_internal_error( "I don't think we are handling this case correctly" );
    }
    /* define parameters */
    while( ( sym = sym->next ) != NULL ) {
        int byref = 0;
        int regcount;
        int prc[ 3 ], fieldofs[ 3 ];
        type = &sym->type;
        size = type_size( type, &align );
        if( size > 2 * XLEN ) {
            type = &char_pointer_type;
            size = align = byref = XLEN;
        }
        reg_pass( type, prc, fieldofs, 1 );
        regcount = prc[ 0 ];
        if( areg[ prc[ 1 ] - 1 ] >= 8 ||
            ( regcount == 2 &&
                ( ( prc[ 1 ] == RC_FLOAT && prc[ 2 ] == RC_FLOAT && areg[ 1 ] >= 7 ) ||
                    ( prc[ 1 ] != prc[ 2 ] && ( areg[ 1 ] >= 8 || areg[ 0 ] >= 8 ) ) ) ) ) {
            if( align < XLEN )
                align = XLEN;
            addr = ( addr + align - 1 ) & -align;
            param_addr = addr;
            addr += size;
        }
        else {
            loc -= regcount * XLEN;

            param_addr = loc;
            for( i = 0; i < regcount; i++ ) {
                const uint32_t t0 = 5;
                const uint32_t s0 = 8;
                if( areg[ prc[ 1 + i ] - 1 ] >= 8 ) {
                    assert( i == 1 && regcount == 2 && !( addr & 7 ) );
                    emit_LW( t0, s0, addr );
                    addr += XLEN;
                    emit_SW( s0, t0, loc + i * 4 );
                }
#ifndef TCC_RISCV_ilp32
                else if( prc[ 1 + i ] == RC_FLOAT ) {
                    // emit_S(0x22, (size / regcount) == 4 ? 2 : 3, 8, 10 + areg[1]++, loc +
                    // (fieldofs[i+1] >> 4)); // fs[wd] FAi, loc(s0)
                    printf( "experimental floating point support" );
                    emit_SW( s0, freg( TREG_F(areg[ 1 ]++) ), loc + i * XLEN ); //todo: check this
                }
#endif
                else {
                    emit_SW( s0, ireg( TREG_R(areg[ 0 ]++) ), loc + i * XLEN );
                }
            }
        }
        sym_push( sym->v & ~SYM_FIELD, &sym->type, ( byref ? VT_LLOCAL : VT_LOCAL ) | VT_LVAL,
            param_addr );
    }
    func_va_list_ofs = addr;
    num_va_regs = 0;
    if( func_var ) {
        const uint32_t s0 = 8;
        for( ; areg[ 0 ] < 8; areg[ 0 ]++ ) {
            num_va_regs++;
            emit_SW( s0, ireg( TREG_R(areg[ 0 ]) ), -XLEN + num_va_regs * XLEN );
        }
    }
#ifdef CONFIG_TCC_BCHECK
    if( tcc_state->do_bounds_check )
        gen_bounds_prolog();
#endif
}

ST_FUNC int gfunc_sret( CType *vt, int variadic, CType *ret, int *ret_align, int *regsize )
{
    int align, size = type_size( vt, &align ), nregs;
    int prc[ 3 ], fieldofs[ 3 ];
    *ret_align = 1;
    *regsize = 8;
    if( size > 16 )
        return 0;
    reg_pass( vt, prc, fieldofs, 1 );
    nregs = prc[ 0 ];
    if( nregs == 2 && prc[ 1 ] != prc[ 2 ] )
        return -1; /* generic code can't deal with this case */
#ifndef TCC_RISCV_ilp32
    if( prc[ 1 ] == RC_FLOAT ) {
        *regsize = size / nregs;
    }
#endif
    ret->t = fieldofs[ 1 ] & VT_BTYPE;
    ret->ref = NULL;
    return nregs;
}

ST_FUNC void arch_transfer_ret_regs( int aftercall )
{
    int prc[ 3 ], fieldofs[ 3 ];
    reg_pass( &vtop->type, prc, fieldofs, 1 );
    assert( prc[ 0 ] == 2 && prc[ 1 ] != prc[ 2 ] && !( fieldofs[ 1 ] >> 4 ) );
    assert( vtop->r == ( VT_LOCAL | VT_LVAL ) );
    vpushv( vtop );
    vtop->type.t = fieldofs[ 1 ] & VT_BTYPE;
    ( aftercall ? store : load )( prc[ 1 ] == RC_INT ? REG_IRET : REG_FRET, vtop );
    vtop->c.i += fieldofs[ 2 ] >> 4;
    vtop->type.t = fieldofs[ 2 ] & VT_BTYPE;
    ( aftercall ? store : load )( prc[ 2 ] == RC_INT ? REG_IRET : REG_FRET, vtop );
    vtop--;
}

ST_FUNC void gfunc_epilog( void )
{
    int v, saved_ind, d, large_ofs_ind;
    const uint32_t ra = 1;
    const uint32_t sp = 2;
    const uint32_t t0 = 5;
    const uint32_t s0 = 8;

#ifdef CONFIG_TCC_BCHECK
    if( tcc_state->do_bounds_check )
        gen_bounds_epilog();
#endif

    loc = ( loc - num_va_regs * PTR_SIZE );
    d = v = ( -loc + 15 ) & -16;


    if( v >= ( 1 << 11 ) ) {
        d = 16;
        emit_LI( t0, v ) emit_ADD( sp, sp, t0 );
    }

    emit_LW( ra, sp, d - PTR_SIZE - ( num_va_regs * PTR_SIZE ) );
    emit_LW( s0, sp, d - 2 * PTR_SIZE - ( num_va_regs * PTR_SIZE ) );
    emit_ADDI( sp, sp, d );
    emit_RET();
    large_ofs_ind = ind;
    if( v >= ( 1 << 11 ) ) {
        emit_ADDI( s0, sp, d - num_va_regs * PTR_SIZE );
        emit_LI( t0, v );
        emit_SUB( sp, sp, t0 );
        gjmp_addr( func_sub_sp_offset + 5 * 4 );
    }
    saved_ind = ind;

    ind = func_sub_sp_offset;
    emit_ADDI( sp, sp, -d );
    emit_SW( sp, ra, d - PTR_SIZE - num_va_regs * PTR_SIZE );
    emit_SW( sp, s0, d - 2 * PTR_SIZE - num_va_regs * PTR_SIZE );

    if( v < ( 1 << 11 ) )
        emit_ADDI( s0, sp, d - num_va_regs * PTR_SIZE );
    else
        gjmp_addr( large_ofs_ind );
    if( ( ind - func_sub_sp_offset ) != 5 * 4 )
        emit_NOP();
    ind = saved_ind;
}

ST_FUNC void gen_va_start( void )
{
    vtop--;
    vset( &char_pointer_type, VT_LOCAL, func_va_list_ofs );
}

ST_FUNC void gen_fill_nops( int bytes )
{
    if( ( bytes & 3 ) )
        tcc_error( "alignment of code section not multiple of 4" );
    while( bytes > 0 ) {
        emit_NOP();
        bytes -= 4;
    }
}

// Patch all branches in list "pointed to" by branch_list_offset to branch to target_offset:
ST_FUNC void gsym_addr( int branch_list_offset, int target_offset )
{
    uint32_t next_branch_offset = branch_list_offset;
    uint32_t target_offset_uint = target_offset;

    // hack so that we can use emmit_<opcode> macros to generate code
    // turn on code generation, but save the state so we can turn it off again if necessary
    int nocode_wanted_old = nocode_wanted; // save the old no code state
    int original_ind = ind;                // save the current pointer location
    nocode_wanted = 0;
    while( next_branch_offset ) {
        int32_t rel_jmp;
        // set the current branch offset (the offset from the data section to write to).
        // Note that the ind variable is a global variable used to set the write location in the
        // generation code it is the offset from cur_text_section->data
        ind = next_branch_offset;
        // rel_jmp can have up to a +-1MiB range (20bits 0 to 0x1fffff)
        rel_jmp = target_offset_uint - ind;
        // get the location that we need to write our next value to.
        next_branch_offset = read32le( cur_text_section->data + ind );
        if( ( rel_jmp + ( 1 << 21 ) ) & ~( ( 1U << 22 ) - 2 ) ) {
            tcc_error( "out-of-range branch chain (> +-1MiB): %#03x", rel_jmp );
        }
        // generate the jmp table
        if( rel_jmp == 4 ) {
            // we just need a nop as PC will increment by 4 for us (this will need to be updated
            // once compressed instructions are added)
            emit_NOP();
        }
        else {
            emit_J_inst( rel_jmp );
        }
    }

    // reset globals back to their original state
    nocode_wanted = nocode_wanted_old;
    ind = original_ind;
}

// Generate forward branch to label:
ST_FUNC int gjmp( int t )
{
    if( nocode_wanted )
        return t;
    // write zeros to the location to fill in later
    o( t );
    return ind - 4;
}

// Generate branch to known address:
ST_FUNC void gjmp_addr( int a )
{
    uint32_t rel_jmp = a - ind;
    // do we have a near jump or a far jump
    if( ( rel_jmp + ( 1 << 21 ) ) & ~( ( 1U << 22 ) - 2 ) ) {
        // far jump
        uint32_t t0 = 5;
        emit_LUI( t0, IMM_HIGH( rel_jmp ) );
        emit_JALR( 0, t0, IMM_LOW( rel_jmp ));
    }
    else {
        // near jump
        emit_J_inst( rel_jmp );
    }
}

ST_FUNC int gjmp_cond( int op, int t )
{
    int tmp;
    int a = vtop->cmp_r & 0xff;
    int b = ( vtop->cmp_r >> 8 ) & 0xff;
    switch( op ) {
        case TOK_ULT: op = 6; break;
        case TOK_UGE: op = 7; break;
        case TOK_ULE:
            op = 7;
            tmp = a;
            a = b;
            b = tmp;
            break;
        case TOK_UGT:
            op = 6;
            tmp = a;
            a = b;
            b = tmp;
            break;
        case TOK_LT: op = 4; break;
        case TOK_GE: op = 5; break;
        case TOK_LE:
            op = 5;
            tmp = a;
            a = b;
            b = tmp;
            break;
        case TOK_GT:
            op = 4;
            tmp = a;
            a = b;
            b = tmp;
            break;
        case TOK_NE: op = 1; break;
        case TOK_EQ: op = 0; break;
    }
    // printf( "[gjmp_cond] generated operation '%d'\n", op );
    o( 0x63 | ( op ^ 1 ) << 12 | a << 15 | b << 20 | 8 << 7 ); // bOP a,b,+4
    return gjmp( t );
}

ST_FUNC int gjmp_append( int n, int t )
{
    void *p;
    /* insert jump list n into t */
    if( n ) {
        uint32_t n1 = n, n2;
        while( ( n2 = read32le( p = cur_text_section->data + n1 ) ) ) n1 = n2;
        write32le( p, t );
        t = n;
    }
    return t;
}

static void gen_carry_addsub( int op );
static int gen_opi_immediate( int op, int fc, int ll );

// ll is set to 1 when generating 'long' code (64-bit stuff)
static void gen_opil( int op, int ll )
{
    int a, b, d, d_hi;

    // handle the case where one of the values is a constant, use an immediate value if we can
    if( ( vtop->r & ( VT_VALMASK | VT_LVAL | VT_SYM ) ) == VT_CONST ) {
        int fc = vtop->c.i;
        if( fc == vtop->c.i && !( ( (unsigned)fc + ( 1 << 11 ) ) >> 12 ) ) {
            int use_register = gen_opi_immediate( op, fc, ll );

            // check if we were able to finish everything, or if more work is required
            if( !use_register ) {
                return;
            }
        }
    }
    // check if we are doing one of the carry add/sub operations
    switch( op ) {
        default: break;
        case TOK_ADDC1:
        case TOK_SUBC1:
        case TOK_ADDC2:
        case TOK_SUBC2: gen_carry_addsub( op ); return;
    }
    gv2( RC_INT, RC_INT );
    a = ireg( vtop[ -1 ].r );
    b = ireg( d_hi = vtop[ 0 ].r ); // backup b for TOK_UMULL
    vtop -= 2; // TODO: Maybe use get_reg_ex so we don't have to mess with vtop?
    d = get_reg( RC_INT );
    vtop++;
    vtop[ 0 ].r = d;
    d = ireg( d );
    switch( op ) {
        default:
            if( op >= TOK_ULT && op <= TOK_GT ) {
                // printf( "[gen_opil]: set comparison op '%d'\n", op );
                vset_VT_CMP( op );
                vtop->cmp_r = a | b << 8;
                break;
            }
            tcc_error( "implement me: %s(%s)", __FUNCTION__, get_tok_str( op, NULL ) );
            break;

        case '+': emit_ADD( d, a, b ); break;
        case '-': emit_SUB( d, a, b ); break;
        case TOK_SAR: emit_SRA( d, a, b ); break;
        case TOK_SHR: emit_SRL( d, a, b ); break;
        case TOK_SHL: emit_SLL( d, a, b ); break;
        case '*': emit_MUL( d, a, b ); break;
        case '/': emit_DIV( d, a, b ); break;
        case '&': emit_AND( d, a, b ); break;
        case '^': emit_XOR( d, a, b ); break;
        case '|': emit_OR( d, a, b ); break;
        case '%': emit_REM( d, a, b ); break;
        case TOK_UMOD: emit_REMU( d, a, b ); break;
        case TOK_PDIV:
        case TOK_UDIV: emit_DIVU( d, a, b ); break;
        case TOK_UMULL:
            vtop[0].r2 = d_hi; // hack to prevent get_reg allocate reg b

            vtop[0].r2 = get_reg(RC_INT);
            d_hi = ireg(vtop[0].r2);
            // §12.1 recommended code sequence is: MULH[[S]U] ; MUL
            emit_MULHU(d_hi, a, b); // high 32-bit
            emit_MUL(d, a, b);    // low 32-bit
            vtop[0].type.t = VT_LLONG | VT_UNSIGNED;
            break;

    }
}

static void gen_carry_addsub( int op )
{
    int tcc_cf;   // tcc register name
    int a, b, cf; // risc-v register name
    switch( op ) {
        default: tcc_error( "unexpected operation: %s", get_tok_str( op, NULL ) ); break;
        case TOK_ADDC1:
        case TOK_SUBC1:
            // for these we need to add L1 and L2 and put the stack into the following state
            // AL H1 H2 CF <- stack top
            // where CF is a newly allocated register and AL is the same register as L1

            // we will start swapping L1 and L2 then allocating a new register
            // on the value stack and copying L1 into it
            // H1 H2 L1 L2 <- stack top
            vswap();
            // H1 H2 L2 L1 <- stack top
            // force the top two stack values to be in registers
            gv2( RC_INT, RC_INT );

            tcc_cf = get_reg( RC_INT );
            // gv( RC_INT );
            vpushv( vtop );
            vtop[ 0 ].r = tcc_cf;
            cf = ireg( vtop[ 0 ].r );
            a = ireg( vtop[ -1 ].r );
            // mov CF <- L1
            load( vtop[ 0 ].r, &vtop[ -1 ] );
            // H1 H2 L2 L1 CF <- stack top

            // rotate so that L1 and L2 are on the top of the stack
            vrotb( 3 );
            vrotb( 3 );
            // H1 H2 CF L2 L1 <- stack top
            cf = ireg( vtop[ -2 ].r );
            b = ireg( vtop[ -1 ].r );
            a = ireg( vtop[ 0 ].r );

            if( op == TOK_ADDC1 ) {
                emit_ADD( a, a, b );
                emit_SLTU( cf, a, cf );
            }
            else {
                emit_SUB( a, a, b );
                emit_SLTU( cf, cf, a );
            }
            // printf( "[gen_carry_addsub]: overflow test\n" );
            vswap();
            //  pop L2 off the stack
            vtop--;
            // H1 H2 CF AL <- stack top
            vrotb( 4 );
            vrotb( 4 );
            vrotb( 4 );
            // AL H1 H2 CF <- stack top
            break;
        case TOK_ADDC2:
        case TOK_SUBC2:
            // for these we need to add H1 and H2 and put the stack into the following state
            // AL CF H1 H2 <- stack top
            // we expect tcc to run two vrotb(3) calls after TOK_SUBC1
            gv2( RC_INT, RC_INT );
            a = ireg( vtop[ -1 ].r );
            b = ireg( vtop[ 0 ].r );
            vtop--;
            if( op == TOK_ADDC2 )
                emit_ADD( a, a, b );
            else
                emit_SUB( a, a, b );
            // AL CF AH <- stack top
            vswap();
            // AL AH CF <- stack top

            gv2( RC_INT, RC_INT );
            cf = ireg( vtop[ 0 ].r );
            a = ireg( vtop[ -1 ].r );
            if( op == TOK_ADDC2 )
                emit_ADD( a, a, cf );
            else
                emit_SUB( a, a, cf );
            // pop CF off the stack
            vtop--;
            // AL AH <- stack top
            break;
    }
}

// generate instructions for binary operations where one of the values is a constant
// fc is the immediate constant
// returns 1 if we need to "fall through" and use the register generating code instead
// otherwise returns 0
static int gen_opi_immediate( int op, int fc, int ll )
{
    // get values from the main stack
    int a, d, rd;
    int m = 31;

    if( ll ) {
        tcc_error( "trying to emit 64bit instruction, gonna have a bad time" );
    }

    vswap();
    gv( RC_INT );
    a = ireg( vtop[ 0 ].r );
    --vtop;
    // d is tcc style register
    d = get_reg( RC_INT );
    // convert to riscv register
    rd = ireg( d );
    ++vtop;
    vswap();

    // TODO switch between 64bit and 32bit operations
    switch( op ) {
        case '-':
            // check if the immediate value is too big and use the registers instead
            if( fc <= -( 1 << 11 ) ) {
                return 1;
            }
            fc = -fc;
        case '+': emit_ADDI( rd, a, fc ); break;
        case TOK_LE:
            if( fc >= ( 1 << 11 ) - 1 ) {
                return 1;
            }
            ++fc;
        case TOK_LT: emit_SLTI( rd, a, fc ); break;
        case TOK_ULE:
            if( fc >= ( 1 << 11 ) - 1 || fc == -1 ) {
                return 1;
            }
            ++fc;
        case TOK_ULT: emit_SLTIU( rd, a, fc ); break;
        case '^': emit_XORI( rd, a, fc ); break;
        case '|': emit_ORI( rd, a, fc ); break;
        case '&': emit_ANDI( rd, a, fc ); break;
        case TOK_SHL:
            fc &= m;
            emit_SLLI( rd, a, fc );
            break;
        case TOK_SHR:
            fc &= m;
            emit_SRLI( rd, a, fc );
            break;
        case TOK_SAR:
            fc &= m;
            emit_SRAI( rd, a, fc );
            break;


        case TOK_UGE: /* -> TOK_ULT */
        case TOK_UGT: /* -> TOK_ULE */
        case TOK_GE:  /* -> TOK_LT */
        case TOK_GT:  /* -> TOK_LE */
            // printf( "[gen_opi_immediate]: op '%d'\n", op );
            gen_opil( op - 1, 0 );
            vtop->cmp_op ^= 1;
            return 0;

        case TOK_NE:
        case TOK_EQ:
            if( fc ) {
                gen_opil( '-', 0 );
                a = ireg( vtop++->r );
            }
            --vtop;
            vset_VT_CMP( op );
            vtop->cmp_r = a | 0 << 8;
            return 0;
        default:
            /*
              default case means we have to bail, since otherwise we're pretending we handled it
              properly as an example, '*' will hit this if RHS is an immediate since RV32M doesn't
              have MULI, so we used to just... not actually compile a multiplication instruction in
              at all
            */
            return 1;
    }

    // push the value to the stack (general case)
    --vtop;
    if( op >= TOK_ULT && op <= TOK_GT ) {
        // printf( "[gen_opi_immediate]: flip '%d'\n", op );
        vset_VT_CMP( TOK_NE );
        vtop->cmp_r = ireg( d ) | 0 << 8;
    }
    else {
        vtop[ 0 ].r = d;
    }
    return 0;
}

ST_FUNC void gen_opi( int op )
{
    gen_opil( op, 0 );
}

#if PTR_SIZE == 8
ST_FUNC void gen_opl( int op )
{
    gen_opil( op, 1 );
}
#endif

/* function to check if a floating point constant at a given
 * stack position is zero. 'i' is the stack offset where 0
 * is the top of the stack, -1 is one item down, etc.
 * taken from gen-arm.c
*/
static int is_zero(int i)
{
  if((vtop[i].r & (VT_VALMASK | VT_LVAL | VT_SYM)) != VT_CONST)
    return 0;
  if (vtop[i].type.t == VT_FLOAT)
    return (vtop[i].c.f == 0.f);
  else if (vtop[i].type.t == VT_DOUBLE)
    return (vtop[i].c.d == 0.0);
  return (vtop[i].c.ld == 0.l);
}

enum FLOAT_OP_TYPE {
    FLOAT_OP_INVALID = -1,
    FLOAT_OP_PLUS = 0,
    FLOAT_OP_MINUS,
    FLOAT_OP_MULT,
    FLOAT_OP_DIV,
    FLOAT_OP_EQ,
    FLOAT_OP_NE,
    FLOAT_OP_GE,
    FLOAT_OP_LT,
    FLOAT_OP_LE,
    FLOAT_OP_GT,
    // signed integer -> float
    FLOAT_OP_SI_F,
    FLOAT_OP_DI_F,
    // unsigned integer -> float
    FLOAT_OP_UNSI_F,
    FLOAT_OP_UNDI_F,
    // conversion between different floating point types
    FLOAT_OP_SF_F,
    FLOAT_OP_DF_F,
    FLOAT_OP_TF_F,
    // float -> signed integer
    FLOAT_OP_SF_I,
    // float -> unsigned integer
    FLOAT_OP_SF_UNI,
    // double -> signed integer
    FLOAT_OP_DF_I,
    // double -> unsigned integer
    FLOAT_OP_DF_UNI,

};

// array of possible floating point operations grouped by
// operation in each row and type in the collumn
static const int float_funcs[][3] = {
    // basic math
    {TOK___addsf3, TOK___adddf3, TOK___addtf3},
    {TOK___subsf3, TOK___subdf3, TOK___subtf3},
    {TOK___mulsf3, TOK___muldf3, TOK___multf3},
    {TOK___divsf3, TOK___divdf3, TOK___divtf3},
    // comparison ops
    {TOK___eqsf2,  TOK___eqdf2, TOK___eqtf2},
    {TOK___nesf2,  TOK___nedf2, TOK___netf2},
    {TOK___gesf2,  TOK___gedf2, TOK___getf2},
    {TOK___ltsf2,  TOK___ltdf2, TOK___lttf2},
    {TOK___lesf2,  TOK___ledf2, TOK___letf2},
    {TOK___gtsf2,  TOK___gtdf2, TOK___gttf2},
    // conversion functions for signed integers
    {TOK___floatsisf, TOK___floatsidf, TOK___floatsitf},
    {TOK___floatdisf, TOK___floatdidf, TOK___floatditf},
    // conversion functions for unsigned integers
    {TOK___floatunsisf, TOK___floatunsidf, TOK___floatunsitf},
    {TOK___floatundisf, TOK___floatundidf, TOK___floatunditf},
    // conversion between different floating point types
    {TOK_ASM_nop,       TOK___truncdfsf2,  TOK___trunctfsf2},
    {TOK___extendsfdf2, TOK_ASM_nop,       TOK___trunctfdf2},
    {TOK___extendsftf2, TOK___extenddftf2, TOK_ASM_nop},
    // conversion from float to signed integers
    {TOK___fixsfsi, TOK___fixsfdi, TOK_ASM_nop},
    // conversion from float to unsigned integers
    {TOK___fixunssfsi, TOK___fixunssfdi, TOK_ASM_nop},
    // conversion from double to signed integers
    {TOK___fixdfsi, TOK___fixdfdi, TOK_ASM_nop},
    // conversion from double to unsigned integers
    {TOK___fixunsdfsi, TOK___fixunsdfdi, TOK_ASM_nop},
};

/* generate a floating point operation 'v = t1 op t2' instruction.
 * The two operands are guaranteed to have the same floating point type.
 * We are assuming that there is no hardware floating point, so we 
 * will use the emulated floating poin operations.
 * TODO: gracefully switch between hardware and software float.
 * This function was taken from arm-gen.c and modified for riscv32.
 */
ST_FUNC void gen_opf(int op) {
    // get the type from the top of the stack
    int type = vtop->type.t & VT_BTYPE;
    // the helper function to call in order to perform the op
    int float_op = FLOAT_OP_INVALID;
    int float_type = 0;
    const int a0 = ireg( REG_IRET );
    switch (type) {
        case VT_FLOAT:
            float_type = 0;
            //printf("[gen_opf]: type = float\n");
            break;
        case VT_DOUBLE:
            float_type = 1;
            //printf("[gen_opf]: type = double\n");
            break;
        case VT_LDOUBLE:
            float_type = 2;
            //printf("[gen_opf]: type = long double\n");
            break;
        default:
            tcc_error("unsuported floating point type: %d", type);
            break;
    }

    switch (op) {
        case '+': float_op = float_funcs[FLOAT_OP_PLUS][float_type]; break;
        case '-': float_op = float_funcs[FLOAT_OP_MINUS][float_type]; break;
        case '*': float_op = float_funcs[FLOAT_OP_MULT][float_type]; break;
        case '/': float_op = float_funcs[FLOAT_OP_DIV][float_type]; break;
        case TOK_EQ: float_op = float_funcs[FLOAT_OP_EQ][float_type]; break;
        case TOK_NE: float_op = float_funcs[FLOAT_OP_NE][float_type]; break;
        case TOK_GE: float_op = float_funcs[FLOAT_OP_GE][float_type]; break;
        case TOK_LT: float_op = float_funcs[FLOAT_OP_LT][float_type]; break;
        case TOK_LE: float_op = float_funcs[FLOAT_OP_LE][float_type]; break;
        case TOK_GT: float_op = float_funcs[FLOAT_OP_GT][float_type]; break;
        default:
            tcc_error("unknown floating point op %x!", op);
            return;
    }
    vpush_helper_func( float_op );
    vrott( 3 );
    gfunc_call( 2 );
    vpushi( 0 );
    vtop->r = REG_FRET;  //FIXME: EQ ~ GT return though IRET
    if (type == VT_DOUBLE)
        vtop->r2 = REG_FRE2;
    else
        vtop->r2 = VT_CONST;

    // Comparison functions in Soft float library routines has unique return semantics
    // note: op `not` is `~`, not `!`
    switch (op) {
        case TOK_LT: emit_SLTZ(a0, a0); break;
        case TOK_LE: emit_SGTZ(a0, a0); emit_SEQZ(a0, a0); break;
        case TOK_GT: emit_SGTZ(a0, a0); break;
        case TOK_GE: emit_SLTZ(a0, a0); emit_SEQZ(a0, a0); break;
        case TOK_EQ: emit_SEQZ(a0, a0); break;
        default:
    }
}

ST_FUNC void gen_cvt_sxtw( void )
{
    /* XXX on risc-v the registers are usually sign-extended already.
       Let's try to not do anything here.  */
    tcc_warning("sign-extend call, doing nothing");
}

#if defined( TCC_TARGET_RISCV32 )
// stubs for riscv32


/* convert integer to floating point type
 * The integer type is stored on the top of the stack, and the output
 * floating point type is passed as 't'
 */
ST_FUNC void gen_cvt_itof( int t )
{
    // get the integer type from the top of the stack
    int type = vtop->type.t & VT_BTYPE;
    int is_unsigned = (vtop->type.t & VT_UNSIGNED) != 0;

    // the helper function to call in order to perform the op
    int float_type = 0;
    int float_op = FLOAT_OP_INVALID;

    switch (t) {
        case VT_FLOAT:   float_type = 0; break;
        case VT_DOUBLE:  float_type = 1; break;
        case VT_LDOUBLE: float_type = 2; break;
        default:
            tcc_error("unsuported floating point type: %d", t);
            return;
    }

    switch (type) {
        case VT_BYTE:
        case VT_SHORT:
        case VT_INT:
        case VT_LONG:
            float_op = is_unsigned ?  FLOAT_OP_UNSI_F : FLOAT_OP_SI_F;
            break;
        case VT_LLONG:
            float_op = is_unsigned ? FLOAT_OP_UNDI_F : FLOAT_OP_DI_F;
            break;
        default:
            tcc_error("unsuported type for itof conversion: %d" , type);
            return;
    }

    assert(float_op != FLOAT_OP_INVALID);
    vpush_helper_func( float_funcs[float_op][float_type] );
    vrott( 2 );
    gfunc_call( 1 );
    vpushi( 0 );
    vtop->r = REG_FRET;
    if (t == VT_DOUBLE)
        vtop->r2 = REG_FRE2;
    else
        vtop->r2 = VT_CONST;
}

ST_FUNC void gen_cvt_ftoi( int t )
{
    // get the floating point type from the top of the stack
    int type = vtop->type.t & VT_BTYPE;
    int is_unsigned = (t & VT_UNSIGNED) != 0;

    // the helper function to call in order to perform the op
    int int_type = -1;
    int float_op = FLOAT_OP_INVALID;

    switch (type) {
        case VT_FLOAT:   float_op = FLOAT_OP_SF_I; break;
        case VT_DOUBLE:  float_op = FLOAT_OP_DF_I; break;
        //case VT_LDOUBLE: float_type = 2; break; // rv32 doesn't support long double
        default:
            tcc_error("unsuported floating point type: %d", type);
            return;
    }
    switch (t & VT_BTYPE) {
        case VT_INT:
        case VT_LONG:
            int_type = 0;
        break;
        case VT_LLONG:
            int_type = 1;;
        break;
        default:
            tcc_error("unsuported type for ftoi conversion: %d", t);
            return;
    }

    assert(int_type != -1);
    vpush_helper_func( float_funcs[float_op + is_unsigned][int_type] );
    vrott( 2 );
    gfunc_call( 1 );
    vpushi( 0 );
    vtop->r = REG_IRET;
    if ((t & VT_BTYPE) == VT_LLONG)
        vtop->r2 = REG_IRE2;
    else
        vtop->r2 = VT_CONST;
}

ST_FUNC void gen_cvt_ftof(int dest_type)
{
    int source_type = vtop->type.t & VT_BTYPE;
    int source_type_idx = 0;
    int dest_type_idx = 0;
    int float_op = FLOAT_OP_INVALID;
    dest_type &= VT_BTYPE;
    if (source_type == dest_type)
        return;

    switch (source_type) {
        case VT_FLOAT:   source_type_idx = 0; break;
        case VT_DOUBLE:  source_type_idx = 1; break;
        case VT_LDOUBLE: source_type_idx = 2; break;
        default:
            tcc_error("unsuported floating point type: %d", source_type);
            return;
    }

    switch (dest_type) {
        case VT_FLOAT:   dest_type_idx = FLOAT_OP_SF_F; break;
        case VT_DOUBLE:  dest_type_idx = FLOAT_OP_DF_F; break;
        case VT_LDOUBLE: dest_type_idx = FLOAT_OP_TF_F; break;
        default:
            tcc_error("unsuported floating point type: %d", dest_type);
            return;
    }

    float_op = float_funcs[dest_type_idx][source_type_idx];
    assert(float_op != TOK_ASM_nop);
    vpush_helper_func(float_op);
    vrott( 2 );
    gfunc_call( 1 );
    vpushi( 0 );
    vtop->type.t = dest_type;
    vtop->r = REG_IRET;
    vtop->r2 = TREG_R( 1 );
}
#endif // TCC_TARGET_RISCV32

/* increment tcov counter */
ST_FUNC void gen_increment_tcov( SValue *sv )
{
    int r1, r2;
    Sym label = { 0 };
    label.type.t = VT_VOID | VT_STATIC;

    vpushv( sv );
    vtop->r = r1 = get_reg( RC_INT );
    r2 = get_reg( RC_INT );
    r1 = ireg( r1 );
    r2 = ireg( r2 );

    // this is a load global pseudo instruction
    greloca( cur_text_section, sv->sym, ind, R_RISCV_PCREL_HI20, 0 );
    put_extern_sym( &label, cur_text_section, ind, 0 );
    emit_AUIPC( r1, 0 );

    greloca( cur_text_section, &label, ind, R_RISCV_PCREL_LO12_I, 0 );
    emit_LW( r2, r1, 0 );

    emit_ADDI( r2, r2, 1 );

    // this is a store global pseudo instruction
    greloca( cur_text_section, sv->sym, ind, R_RISCV_PCREL_HI20, 0 );
    label.c = 0; /* force new local ELF symbol */
    put_extern_sym( &label, cur_text_section, ind, 0 );
    emit_AUIPC( r1, 0 );

    greloca( cur_text_section, &label, ind, R_RISCV_PCREL_LO12_S, 0 );
    emit_SW( r2, r1, 0 );
    vpop();
}

ST_FUNC void ggoto( void )
{
    gcall_or_jmp( 0 );
    vtop--;
}

ST_FUNC void gen_vla_sp_save( int addr )
{
    // ES(0x23, 3, 8, 2, addr); // sd sp, fc(s0)
    emit_SW( 8, 2, addr );
}

ST_FUNC void gen_vla_sp_restore( int addr )
{
    // EI(0x03, 3, 2, 8, addr); // ld sp, fc(s0)
    emit_LW( 2, 8, addr );
}

ST_FUNC void gen_vla_alloc( CType *type, int align )
{
    int rr;
#if defined( CONFIG_TCC_BCHECK )
    if( tcc_state->do_bounds_check )
        vpushv( vtop );
#endif
    rr = ireg( gv( RC_INT ) );
#if defined( CONFIG_TCC_BCHECK )
    if( tcc_state->do_bounds_check )
        emit_ADDI(rr, rr, 15+1); // addi RR, RR, 15+1
    else
#endif
        emit_ADDI(rr, rr, 15); // addi RR, RR, 15
    emit_ANDI(rr,rr,-16); // andi, RR, RR, -16
    emit_SUB(2,2,rr); // sub sp, sp, rr
    vpop();
#if defined( CONFIG_TCC_BCHECK )
    if( tcc_state->do_bounds_check ) {
        const uint32_t a0 = 10;
        const uint32_t sp = 2;

        vpushi( 0 );
        vtop->r = TREG_R( 0 );
        // o(0x00010513); /* mv a0,sp */
        emit_MV( a0, sp );
        vswap();
        vpush_helper_func( TOK___bound_new_region );
        vrott( 3 );
        gfunc_call( 2 );
        func_bound_add_epilog = 1;
    }
#endif
}
#endif

