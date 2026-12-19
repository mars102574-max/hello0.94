import Direct300.Schedule

namespace Direct300.S4291

def slice : Slice := ⟨15229226986, 15232613015, 49951276434, 49962921440, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 211627 := by decide +kernel

def plan : Schedule 15229226986 15232613015 49951276434 49962921440 :=
  .leaf slice bounds.1

end Direct300.S4291
