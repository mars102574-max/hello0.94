import Direct300.Schedule

namespace Direct300.S7155

def slice : Slice := ⟨24809072144, 24812383100, 83299632334, 83311276283, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206935 := by decide +kernel

def plan : Schedule 24809072144 24812383100 83299632334 83311276283 :=
  .leaf slice bounds.1

end Direct300.S7155
