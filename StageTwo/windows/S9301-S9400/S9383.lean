import Direct300.Schedule

namespace Direct300.S9383

def slice : Slice := ⟨32141095289, 32144367899, 109242351609, 109253995556, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204539 := by decide +kernel

def plan : Schedule 32141095289 32144367899 109242351609 109253995556 :=
  .leaf slice bounds.1

end Direct300.S9383
