import Direct300.Schedule

namespace Direct300.S1819

def slice : Slice := ⟨6719540073, 6723059332, 21164813124, 21176458135, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219954 := by decide +kernel

def plan : Schedule 6719540073 6723059332 21164813124 21176458135 :=
  .leaf slice bounds.1

end Direct300.S1819
