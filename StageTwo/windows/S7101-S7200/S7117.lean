import Direct300.Schedule

namespace Direct300.S7117

def slice : Slice := ⟨24683240958, 24686552677, 82857162255, 82868806206, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206983 := by decide +kernel

def plan : Schedule 24683240958 24686552677 82857162255 82868806206 :=
  .leaf slice bounds.1

end Direct300.S7117
