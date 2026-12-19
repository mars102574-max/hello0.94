import Direct300.Schedule

namespace Direct300.S6512

def slice : Slice := ⟨22675845885, 22679170367, 75812572866, 75824216813, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207781 := by decide +kernel

def plan : Schedule 22675845885 22679170367 75812572866 75824216813 :=
  .leaf slice bounds.1

end Direct300.S6512
