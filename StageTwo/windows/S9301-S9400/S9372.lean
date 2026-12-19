import Direct300.Schedule

namespace Direct300.S9372

def slice : Slice := ⟨32105095588, 32108368363, 109114268164, 109125912115, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204549 := by decide +kernel

def plan : Schedule 32105095588 32108368363 109114268164 109125912115 :=
  .leaf slice bounds.1

end Direct300.S9372
