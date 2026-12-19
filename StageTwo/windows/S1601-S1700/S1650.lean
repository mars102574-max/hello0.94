import Direct300.Schedule

namespace Direct300.S1650

def slice : Slice := ⟨6123466813, 6127001861, 19196806533, 19208451540, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220941 := by decide +kernel

def plan : Schedule 6123466813 6127001861 19196806533 19208451540 :=
  .leaf slice bounds.1

end Direct300.S1650
