import Direct300.Schedule

namespace Direct300.S8273

def slice : Slice := ⟨28498888261, 28502178572, 96317567770, 96329211718, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205645 := by decide +kernel

def plan : Schedule 28498888261 28502178572 96317567770 96329211718 :=
  .leaf slice bounds.1

end Direct300.S8273
