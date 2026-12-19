import Direct300.Schedule

namespace Direct300.S6310

def slice : Slice := ⟨22003841211, 22007170244, 73460495084, 73472139035, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208065 := by decide +kernel

def plan : Schedule 22003841211 22007170244 73460495084 73472139035 :=
  .leaf slice bounds.1

end Direct300.S6310
