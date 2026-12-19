import Direct300.Schedule

namespace Direct300.S2901

def slice : Slice := ⟨10484174446, 10487619999, 33764713327, 33776358338, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215348 := by decide +kernel

def plan : Schedule 10484174446 10487619999 33764713327 33776358338 :=
  .leaf slice bounds.1

end Direct300.S2901
