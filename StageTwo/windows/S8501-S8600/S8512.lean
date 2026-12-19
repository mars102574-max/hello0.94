import Direct300.Schedule

namespace Direct300.S8512

def slice : Slice := ⟨29284791720, 29288078011, 99100471677, 99112115627, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205394 := by decide +kernel

def plan : Schedule 29284791720 29288078011 99100471677 99112115627 :=
  .leaf slice bounds.1

end Direct300.S8512
