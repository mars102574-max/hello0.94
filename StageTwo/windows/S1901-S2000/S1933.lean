import Direct300.Schedule

namespace Direct300.S1933

def slice : Slice := ⟨7120177259, 7123686745, 22492344201, 22503989211, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219343 := by decide +kernel

def plan : Schedule 7120177259 7123686745 22492344201 22503989211 :=
  .leaf slice bounds.1

end Direct300.S1933
