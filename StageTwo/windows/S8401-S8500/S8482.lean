import Direct300.Schedule

namespace Direct300.S8482

def slice : Slice := ⟨29186195284, 29189482073, 98751153193, 98762797144, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205425 := by decide +kernel

def plan : Schedule 29186195284 29189482073 98751153193 98762797144 :=
  .leaf slice bounds.1

end Direct300.S8482
