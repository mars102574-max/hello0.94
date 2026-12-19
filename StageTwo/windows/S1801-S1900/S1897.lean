import Direct300.Schedule

namespace Direct300.S1897

def slice : Slice := ⟨6993780144, 6997292647, 22073123861, 22084768871, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219532 := by decide +kernel

def plan : Schedule 6993780144 6997292647 22073123861 22084768871 :=
  .leaf slice bounds.1

end Direct300.S1897
