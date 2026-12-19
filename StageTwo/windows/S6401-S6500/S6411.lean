import Direct300.Schedule

namespace Direct300.S6411

def slice : Slice := ⟨22339958451, 22343285189, 74636533975, 74648177925, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207922 := by decide +kernel

def plan : Schedule 22339958451 22343285189 74636533975 74648177925 :=
  .leaf slice bounds.1

end Direct300.S6411
