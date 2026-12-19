import Direct300.Schedule

namespace Direct300.S2771

def slice : Slice := ⟨10035791071, 10039243729, 32250862101, 32262507110, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215792 := by decide +kernel

def plan : Schedule 10035791071 10039243729 32250862101 32262507110 :=
  .leaf slice bounds.1

end Direct300.S2771
