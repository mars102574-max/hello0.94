import Direct300.Schedule

namespace Direct300.S8132

def slice : Slice := ⟨28034782310, 28038075052, 94675770902, 94687414850, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205797 := by decide +kernel

def plan : Schedule 28034782310 28038075052 94675770902 94687414850 :=
  .leaf slice bounds.1

end Direct300.S8132
