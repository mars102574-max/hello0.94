import Direct300.Schedule

namespace Direct300.S2741

def slice : Slice := ⟨9932185174, 9935639523, 31901511820, 31913156829, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215897 := by decide +kernel

def plan : Schedule 9932185174 9935639523 31901511820 31913156829 :=
  .leaf slice bounds.1

end Direct300.S2741
