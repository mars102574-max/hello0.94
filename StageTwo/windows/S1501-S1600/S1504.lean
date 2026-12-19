import Direct300.Schedule

namespace Direct300.S1504

def slice : Slice := ⟨5606256134, 5609806314, 17496635156, 17508280165, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221887 := by decide +kernel

def plan : Schedule 5606256134 5609806314 17496635156 17508280165 :=
  .leaf slice bounds.1

end Direct300.S1504
