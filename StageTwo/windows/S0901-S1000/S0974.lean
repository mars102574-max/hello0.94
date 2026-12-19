import Direct300.Schedule

namespace Direct300.S0974

def slice : Slice := ⟨3707771682, 3711390454, 11327648915, 11339280886, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 226174 := by decide +kernel

def plan : Schedule 3707771682 3711390454 11327648915 11339280886 :=
  .leaf slice bounds.1

end Direct300.S0974
