import Direct300.Schedule

namespace Direct300.S8134

def slice : Slice := ⟨28041367777, 28044660485, 94699058800, 94710702751, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205795 := by decide +kernel

def plan : Schedule 28041367777 28044660485 94699058800 94710702751 :=
  .leaf slice bounds.1

end Direct300.S8134
