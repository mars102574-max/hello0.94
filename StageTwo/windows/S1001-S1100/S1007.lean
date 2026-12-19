import Direct300.Schedule

namespace Direct300.S1007

def slice : Slice := ⟨3827099949, 3830713056, 11711503915, 11723135884, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225820 := by decide +kernel

def plan : Schedule 3827099949 3830713056 11711503915 11723135884 :=
  .leaf slice bounds.1

end Direct300.S1007
