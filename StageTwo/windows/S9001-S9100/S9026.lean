import Direct300.Schedule

namespace Direct300.S9026

def slice : Slice := ⟨30971807487, 30975085532, 105085461669, 105097105621, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204878 := by decide +kernel

def plan : Schedule 30971807487 30975085532 105085461669 105097105621 :=
  .leaf slice bounds.1

end Direct300.S9026
