#!/bin/bash
#SBATCH -J FT_DOWNLOAD
#SBATCH -p gpu
#SBATCH -c 16
#SBATCH --mem=16G
#SBATCH -t 48:00:00
#SBATCH -o logs/%x-%j.out

uv run data/code/download/folketinget_speech.py --scan-concurrency 8 --audio-only

