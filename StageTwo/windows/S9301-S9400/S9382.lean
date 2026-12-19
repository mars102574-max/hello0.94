import Direct300.Schedule

namespace Direct300.S9382

def slice : Slice := ⟨32137822663, 32141095289, 109230707658, 109242351609, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204540 := by decide +kernel

def plan : Schedule 32137822663 32141095289 109230707658 109242351609 :=
  .leaf slice bounds.1

end Direct300.S9382
