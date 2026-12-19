import Direct300.Schedule

namespace Direct300.S1951

def slice : Slice := ⟨7183335353, 7186843353, 22701954369, 22713599378, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219250 := by decide +kernel

def plan : Schedule 7183335353 7186843353 22701954369 22713599378 :=
  .leaf slice bounds.1

end Direct300.S1951
