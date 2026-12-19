import Direct300.Schedule

namespace Direct300.S0066

def slice : Slice := ⟨286866500, 290945533, 759566599, 771020874, 11454275⟩

theorem bounds : slice.Valid ∧ slice.pages = 254940 := by decide +kernel

def plan : Schedule 286866500 290945533 759566599 771020874 :=
  .leaf slice bounds.1

end Direct300.S0066
