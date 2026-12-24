module

public import DSTriviality.CurvSphere
public import DSTriviality.CurvHalf

/-!
# The statements of `StatementCurved.lean`
-/

@[expose] public section

namespace FlatTriviality

/-- **The limit on the sphere at the critical coupling continues to the free field with `M² = 2H²` on de Sitter space.** -/
theorem de_sitter_free : DeSitterFree := DSTriviality.Mink.dS_free

/-- **The limits (a) and (b) in the half-space continue to free fields with `M² = -2` on anti-de Sitter space.** -/
theorem anti_de_sitter_free : AntiDeSitterFree := DSTriviality.Mink.adS_free

end FlatTriviality
