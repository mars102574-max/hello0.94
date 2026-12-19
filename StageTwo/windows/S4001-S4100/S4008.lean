import Direct300.Schedule

namespace Direct300.S4008

def slice : Slice := ⟨14269546010, 14272942268, 46655738764, 46667383773, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212267 := by decide +kernel

def plan : Schedule 14269546010 14272942268 46655738764 46667383773 :=
  .leaf slice bounds.1

end Direct300.S4008
