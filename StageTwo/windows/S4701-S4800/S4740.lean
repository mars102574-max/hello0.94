import Direct300.Schedule

namespace Direct300.S4740

def slice : Slice := ⟨16746063176, 16749434087, 55179494518, 55191138466, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210682 := by decide +kernel

def plan : Schedule 16746063176 16749434087 55179494518 55191138466 :=
  .leaf slice bounds.1

end Direct300.S4740
