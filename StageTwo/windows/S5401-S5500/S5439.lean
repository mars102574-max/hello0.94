import Direct300.Schedule

namespace Direct300.S5439

def slice : Slice := ⟨19095082181, 19098432829, 63318615153, 63330259101, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209416 := by decide +kernel

def plan : Schedule 19095082181 19098432829 63318615153 63330259101 :=
  .leaf slice bounds.1

end Direct300.S5439
