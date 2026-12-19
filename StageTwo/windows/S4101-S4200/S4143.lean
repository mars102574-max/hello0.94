import Direct300.Schedule

namespace Direct300.S4143

def slice : Slice := ⟨14727705609, 14731096894, 48227815036, 48239460047, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211956 := by decide +kernel

def plan : Schedule 14727705609 14731096894 48227815036 48239460047 :=
  .leaf slice bounds.1

end Direct300.S4143
