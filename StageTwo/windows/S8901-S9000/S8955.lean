import Direct300.Schedule

namespace Direct300.S8955

def slice : Slice := ⟨30739026504, 30742305656, 104258741264, 104270385211, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204947 := by decide +kernel

def plan : Schedule 30739026504 30742305656 104258741264 104270385211 :=
  .leaf slice bounds.1

end Direct300.S8955
