import Direct300.Schedule

namespace Direct300.S2715

def slice : Slice := ⟨9842352124, 9845807955, 31598741575, 31610386584, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215990 := by decide +kernel

def plan : Schedule 9842352124 9845807955 31598741575 31610386584 :=
  .leaf slice bounds.1

end Direct300.S2715
