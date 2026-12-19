import Direct300.Schedule

namespace Direct300.S2644

def slice : Slice := ⟨9596840232, 9600300191, 30771945903, 30783590915, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 216248 := by decide +kernel

def plan : Schedule 9596840232 9600300191 30771945903 30783590915 :=
  .leaf slice bounds.1

end Direct300.S2644
