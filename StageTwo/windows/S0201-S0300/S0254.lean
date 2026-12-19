import Direct300.Schedule

namespace Direct300.S0254

def slice : Slice := ⟨1033870471, 1037742638, 2948442887, 2960103152, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 242011 := by decide +kernel

def plan : Schedule 1033870471 1037742638 2948442887 2960103152 :=
  .leaf slice bounds.1

end Direct300.S0254
