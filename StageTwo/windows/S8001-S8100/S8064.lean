import Direct300.Schedule

namespace Direct300.S8064

def slice : Slice := ⟨27810834872, 27814128804, 93883982341, 93895626293, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205871 := by decide +kernel

def plan : Schedule 27810834872 27814128804 93883982341 93895626293 :=
  .leaf slice bounds.1

end Direct300.S8064
