import Direct300.Schedule

namespace Direct300.S1785

def slice : Slice := ⟨6599832168, 6603354471, 20768882806, 20780527813, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220144 := by decide +kernel

def plan : Schedule 6599832168 6603354471 20768882806 20780527813 :=
  .leaf slice bounds.1

end Direct300.S1785
