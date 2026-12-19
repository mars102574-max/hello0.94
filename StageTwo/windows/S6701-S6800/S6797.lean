import Direct300.Schedule

namespace Direct300.S6797

def slice : Slice := ⟨23622440931, 23625759247, 79131098444, 79142742393, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207395 := by decide +kernel

def plan : Schedule 23622440931 23625759247 79131098444 79142742393 :=
  .leaf slice bounds.1

end Direct300.S6797
