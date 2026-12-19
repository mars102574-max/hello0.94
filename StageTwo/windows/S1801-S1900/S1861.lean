import Direct300.Schedule

namespace Direct300.S1861

def slice : Slice := ⟨6867273263, 6870788845, 21653903522, 21665548529, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 219724 := by decide +kernel

def plan : Schedule 6867273263 6870788845 21653903522 21665548529 :=
  .leaf slice bounds.1

end Direct300.S1861
