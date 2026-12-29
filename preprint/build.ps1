$ErrorActionPreference = "Stop"
Push-Location $PSScriptRoot
try {
    pdflatex -interaction=nonstopmode erdos_straus_preprint.tex
    if ($LASTEXITCODE -ne 0) { throw "pdflatex pass 1 failed ($LASTEXITCODE)" }
    bibtex erdos_straus_preprint
    if ($LASTEXITCODE -ne 0) { throw "bibtex (en) failed ($LASTEXITCODE)" }
    pdflatex -interaction=nonstopmode erdos_straus_preprint.tex
    if ($LASTEXITCODE -ne 0) { throw "pdflatex pass 2 failed ($LASTEXITCODE)" }
    pdflatex -interaction=nonstopmode erdos_straus_preprint.tex
    if ($LASTEXITCODE -ne 0) { throw "pdflatex pass 3 failed ($LASTEXITCODE)" }
    Write-Output "Built erdos_straus_preprint.pdf successfully."

    xelatex -interaction=nonstopmode erdos_straus_preprint_zh.tex
    if ($LASTEXITCODE -ne 0) { throw "xelatex pass 1 failed ($LASTEXITCODE)" }
    bibtex erdos_straus_preprint_zh
    if ($LASTEXITCODE -ne 0) { throw "bibtex (zh) failed ($LASTEXITCODE)" }
    xelatex -interaction=nonstopmode erdos_straus_preprint_zh.tex
    if ($LASTEXITCODE -ne 0) { throw "xelatex pass 2 failed ($LASTEXITCODE)" }
    xelatex -interaction=nonstopmode erdos_straus_preprint_zh.tex
    if ($LASTEXITCODE -ne 0) { throw "xelatex pass 3 failed ($LASTEXITCODE)" }
    Write-Output "Built erdos_straus_preprint_zh.pdf successfully."
} finally {
    Pop-Location
}
