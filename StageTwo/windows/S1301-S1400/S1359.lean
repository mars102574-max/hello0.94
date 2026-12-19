import Direct300.Schedule

namespace Direct300.S1359

def slice : Slice := ⟨5090282940, 5093849824, 15808108787, 15819753796, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222931 := by decide +kernel

def plan : Schedule 5090282940 5093849824 15808108787 15819753796 :=
  .leaf slice bounds.1

end Direct300.S1359
