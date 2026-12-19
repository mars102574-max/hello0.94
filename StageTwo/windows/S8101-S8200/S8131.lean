import Direct300.Schedule

namespace Direct300.S8131

def slice : Slice := ⟨28031489550, 28034782310, 94664126951, 94675770902, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205798 := by decide +kernel

def plan : Schedule 28031489550 28034782310 94664126951 94675770902 :=
  .leaf slice bounds.1

end Direct300.S8131
