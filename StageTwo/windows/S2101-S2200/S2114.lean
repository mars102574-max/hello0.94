import Direct300.Schedule

namespace Direct300.S2114

def slice : Slice := ⟨7754086649, 7757581840, 24600090908, 24611735917, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218450 := by decide +kernel

def plan : Schedule 7754086649 7757581840 24600090908 24611735917 :=
  .leaf slice bounds.1

end Direct300.S2114
