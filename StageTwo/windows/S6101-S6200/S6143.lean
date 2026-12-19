import Direct300.Schedule

namespace Direct300.S6143

def slice : Slice := ⟨21447568147, 21450901063, 71515955533, 71527599484, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208308 := by decide +kernel

def plan : Schedule 21447568147 21450901063 71515955533 71527599484 :=
  .leaf slice bounds.1

end Direct300.S6143
