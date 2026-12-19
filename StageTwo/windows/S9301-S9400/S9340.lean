import Direct300.Schedule

namespace Direct300.S9340

def slice : Slice := ⟨32000358910, 32003632163, 108741661783, 108753305732, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204579 := by decide +kernel

def plan : Schedule 32000358910 32003632163 108741661783 108753305732 :=
  .leaf slice bounds.1

end Direct300.S9340
