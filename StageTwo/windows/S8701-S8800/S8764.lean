import Direct300.Schedule

namespace Direct300.S8764

def slice : Slice := ⟨30112418643, 30115700825, 102034746927, 102046390876, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205137 := by decide +kernel

def plan : Schedule 30112418643 30115700825 102034746927 102046390876 :=
  .leaf slice bounds.1

end Direct300.S8764
