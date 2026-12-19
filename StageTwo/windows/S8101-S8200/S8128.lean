import Direct300.Schedule

namespace Direct300.S8128

def slice : Slice := ⟨28021611166, 28024903978, 94629195102, 94640839052, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205801 := by decide +kernel

def plan : Schedule 28021611166 28024903978 94629195102 94640839052 :=
  .leaf slice bounds.1

end Direct300.S8128
