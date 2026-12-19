import Direct300.Schedule

namespace Direct300.S5737

def slice : Slice := ⟨20092406770, 20095749625, 66788512074, 66800156025, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208929 := by decide +kernel

def plan : Schedule 20092406770 20095749625 66788512074 66800156025 :=
  .leaf slice bounds.1

end Direct300.S5737
