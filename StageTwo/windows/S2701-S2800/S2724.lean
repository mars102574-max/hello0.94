import Direct300.Schedule

namespace Direct300.S2724

def slice : Slice := ⟨9873452543, 9876907860, 31703546657, 31715191669, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 215958 := by decide +kernel

def plan : Schedule 9873452543 9876907860 31703546657 31715191669 :=
  .leaf slice bounds.1

end Direct300.S2724
