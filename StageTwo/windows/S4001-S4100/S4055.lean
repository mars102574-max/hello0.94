import Direct300.Schedule

namespace Direct300.S4055

def slice : Slice := ⟨14429129768, 14432524274, 47203054207, 47214699216, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212157 := by decide +kernel

def plan : Schedule 14429129768 14432524274 47203054207 47214699216 :=
  .leaf slice bounds.1

end Direct300.S4055
