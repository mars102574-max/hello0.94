import Direct300.Schedule

namespace Direct300.S9373

def slice : Slice := ⟨32108368363, 32111641123, 109125912115, 109137556065, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204548 := by decide +kernel

def plan : Schedule 32108368363 32111641123 109125912115 109137556065 :=
  .leaf slice bounds.1

end Direct300.S9373
