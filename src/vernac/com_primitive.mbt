// Port of vernac/comPrimitive.ml (+ comPrimitive.mli): the [Primitive]
// command, declaring a constant bound to a primitive operation or type.
//
// Deviations:
// - [Exninfo.capture]/[Exninfo.iraise] of the [UnableToUnify] handler: the
//   [PretypeError] is raised with the location of the original error (if
//   it was located), which is the information OCaml re-attaches.

///|
fn cprim_declare(
  loc? : @lib.Loc,
  id : String,
  entry : DeclarePrimitiveEntry,
) -> Unit raise {
  let _ : @kernel.Constant = declare_constant(
    loc?,
    name=id,
    kind=IsPrimitive,
    PrimitiveEntry(entry),
  )
  @lib.Flags::if_verbose(
    x => @lib.Feedback::msg_info(x),
    @lib.str(id) + @lib.str(" is declared"),
  )
}

///|
/// [ComPrimitive.do_primitive id udecl prim typopt]: [Primitive id@{udecl}
/// : typ := #prim].
pub fn do_primitive(
  id : Lident,
  udecl : @interp.UniverseDeclExpr?,
  prim : @kernel.OpOrType,
  typopt : @interp.ConstrExpr?,
) -> Unit raise {
  if @interp.dump() {
    @interp.dump_definition(id, false, "ax")
  }
  let loc = id.loc
  let id = id.v
  match typopt {
    None => {
      if udecl is Some(_) {
        @lib.CErrors::user_err(
          loc?,
          @lib.strbrk(
            "Cannot use a universe declaration without a type when declaring primitives.",
          ),
        )
      }
      let e = primitive_entry(prim)
      cprim_declare(loc?, id, e)
    }
    Some(typ) => {
      let env = @library.Global::env()
      let (evd, udecl) = @interp.interp_univ_decl_opt(env, udecl)
      let auctx = prim.univs()
      let (evd, u) = evd.fresh_abstract_instance(auctx)
      let expected_typ = @kernel.type_of_prim_or_type(env, u, prim)
      let (evd, (typ, _impls)) = @interp.interp_type_evars_impls(
        impls=@interp.empty_internalization_env,
        env,
        evd,
        typ,
      )
      let evd = @pretyping.unify_delay(env, evd, typ, expected_typ) catch {
        exn =>
          match @lib.Loc::strip(exn) {
            @pretyping.UnableToUnify(evd, e) => {
              let err = @pretyping.PretypeError(
                env,
                evd,
                CannotUnify(typ, expected_typ, Some(e)),
              )
              @lib.Loc::raise_with_loc(err, loc?=@lib.Loc::get_loc(exn))
            }
            _ => raise exn
          }
      }
      @pretyping.check_evars_are_solved(program_mode=false, env, evd)
      let evd = evd.minimize_universes()
      let (_qvars, uvars) = @engine.universes_of_constr_e(evd, typ)
      let evd = evd.restrict_ustate(uvars)
      let typ = @engine.to_constr(evd, typ)
      let univ_poly = !auctx.is_empty()
      let poly = @engine.PolyFlags::of_univ_poly(univ_poly)
      let univ_entry = evd.check_univ_decl(poly~, udecl)
      let entry = primitive_entry(types=(typ, univ_entry), prim)
      cprim_declare(loc?, id, entry)
    }
  }
}
