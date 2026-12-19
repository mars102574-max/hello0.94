import Direct300.Schedule

namespace Direct300.S5032

def slice : Slice := ⟨17729069817, 17732431893, 58579527743, 58591171692, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210130 := by decide +kernel

def plan : Schedule 17729069817 17732431893 58579527743 58591171692 :=
  .leaf slice bounds.1

end Direct300.S5032
