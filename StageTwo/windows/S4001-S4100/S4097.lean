import Direct300.Schedule

namespace Direct300.S4097

def slice : Slice := ⟨14571667253, 14575060212, 47692144603, 47703789612, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212060 := by decide +kernel

def plan : Schedule 14571667253 14575060212 47692144603 47703789612 :=
  .leaf slice bounds.1

end Direct300.S4097
