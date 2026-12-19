import Direct300.Schedule

namespace Direct300.S2600

def slice : Slice := ⟨9444543311, 9448005889, 30259565488, 30271210499, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216412 := by decide +kernel

def plan : Schedule 9444543311 9448005889 30259565488 30271210499 :=
  .leaf slice bounds.1

end Direct300.S2600
