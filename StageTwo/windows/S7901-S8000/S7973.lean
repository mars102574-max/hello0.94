import Direct300.Schedule

namespace Direct300.S7973

def slice : Slice := ⟨27511013299, 27514308838, 92824382947, 92836026894, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205972 := by decide +kernel

def plan : Schedule 27511013299 27514308838 92824382947 92836026894 :=
  .leaf slice bounds.1

end Direct300.S7973
