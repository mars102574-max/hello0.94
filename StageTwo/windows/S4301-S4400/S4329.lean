import Direct300.Schedule

namespace Direct300.S4329

def slice : Slice := ⟨15357871696, 15361256409, 50393786789, 50405431801, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211545 := by decide +kernel

def plan : Schedule 15357871696 15361256409 50393786789 50405431801 :=
  .leaf slice bounds.1

end Direct300.S4329
