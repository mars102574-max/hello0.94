import Direct300.Schedule

namespace Direct300.S1651

def slice : Slice := ⟨6127001861, 6130536812, 19208451540, 19220096552, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 220935 := by decide +kernel

def plan : Schedule 6127001861 6130536812 19208451540 19220096552 :=
  .leaf slice bounds.1

end Direct300.S1651
