import Direct300.Schedule

namespace Direct300.S2479

def slice : Slice := ⟨9025120420, 9028590456, 28850519347, 28862164359, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 216878 := by decide +kernel

def plan : Schedule 9025120420 9028590456 28850519347 28862164359 :=
  .leaf slice bounds.1

end Direct300.S2479
